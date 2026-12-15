module
public import Proofs.ArtinGalois.CombinatoricsGraphNs618CoreArithmetic2646
public import Proofs.CoreArithmetic.CombinatoricsGraphNs618CoreArithmeticExists

namespace PlacedTensorLiouville.CombinatoricsGraphNs618
end PlacedTensorLiouville.CombinatoricsGraphNs618
open PlacedTensorLiouville.CombinatoricsGraphNs618

@[expose] public section

noncomputable section
open MeasureTheory
open scoped NNReal BigOperators NumberField
namespace AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs604
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 PlacedTensorLiouville.MatrixLinearNs370.CombinatoricsGraphNs104 CoreArithmeticNs3666 AnalyticZeroFree.Field AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem card_exists_lem_86 {w : CombinatoricsGraphNs232 L} {c₂ cF : ℕ} {sc : CoreArithmeticNs3364} {g : CoreArithmeticNs2422} {val_fld_3224 : ℝ} {σ : L ≃ₐ[ℚ] L} {p : CoreArithmeticNs226 L}
    {κ : Type} [Fintype κ] [DecidableEq κ] (K : ArtinGaloisNs1510 w c₂ cF sc g val_fld_3224 σ p κ) (hΓ : 1 < K.Γ) {N : ℕ} [NeZero N]
    (hN : K.SchemesCurvesNs40 N) {X : towerBound → convexMeasureDef_696 w.D N} (hX : MatrixLinearNs1134 X) :
    ∃ (m : ℕ) (R : towerBound → Fin m), MatrixLinearNs1134 R ∧ Indep (artinGaloisDef_854 p X) R ∧
      Setoid.ker (mvpoly_poly_eq_lem_28 (artinGaloisDef_854 p X) R) = Setoid.ker X ∧ (m : ℝ) ≤ (N : ℝ) ^ Fintype.card w.D := by
  classical
  have hPN : (p.1.P : ℕ) ∣ N := by
    obtain ⟨k, hk⟩ := K.prop_fld_772
    have core_arithmetic_exists_lem_758 : k ≠ 0 := by
      rintro rfl
      rw [hk, pow_zero] at hΓ
      exact lt_irrefl _ hΓ
    have h1 : (p.1.P : ℕ) ∣ K.Γ := by
      rw [hk]
      exact dvd_pow_self _ core_arithmetic_exists_lem_758
    exact h1.trans ((dvd_pow_self _ two_ne_zero).trans hN.2.1)
  let φ : convexMeasureDef_696 w.D N →+ PrimeZmodPrimeStruct p.1.P :=
    { toFun := fun x => ∑ c, ZMod.castHom hPN (PrimeZmodPrimeStruct p.1.P) (x c) * p.1.ι (w.matrix_linear_eq_of_mvpoly_poly_lem 1 c)
      map_zero' := by simp
      map_add' := by
        intro x y
        simp only [Pi.add_apply, map_add, add_mul, Finset.sum_add_distrib] }
  have hcap : ∀ o, artinGaloisDef_854 p X o = φ (X o) := by
    intro o
    simp only [artinGaloisDef_854, CombinatoricsGraphNs232.artinGaloisDef_1058, core_arithmetic_iff_lem_206, map_sum, zsmul_eq_mul, Int.cast_natCast, φ,
      AddMonoidHom.coe_mk, ZeroHom.coe_mk, ZMod.castHom_apply, ZMod.cast_eq_val, map_mul, map_natCast]
  let f : convexMeasureDef_696 w.D N →+ φ.range := φ.rangeRestrict
  let E : towerBound → φ.range := fun o => f (X o)
  have hE : MatrixLinearNs1134 E := hX.comp (convex_measure_prop_of_surj_lem_8 f φ.rangeRestrict_surjective)
  have h_step_hyp_17380 : ∀ o, artinGaloisDef_854 p X o = (E o : PrimeZmodPrimeStruct p.1.P) := fun o => hcap o
  have h_cont_hyp_36 : 0 < Fintype.card (convexMeasureDef_696 w.D N) := Fintype.card_pos_iff.2 ⟨X (Classical.arbitrary towerBound)⟩
  have h_eq_hyp_666 : 0 < Fintype.card φ.range := Fintype.card_pos_iff.2 ⟨E (Classical.arbitrary towerBound)⟩
  have h_step_hyp_26934 : ∀ d, Fintype.card {a // f a = d} * Fintype.card φ.range = Fintype.card (convexMeasureDef_696 w.D N) := by
    intro d
    have h1 : card_abs_prod_le_lem (fun ω => E ω = d) = 1 / Fintype.card φ.range := hE.2 d
    rw [convex_measure_eq_lem_1192 hX (fun a => f a = d), ComplexAnalyticNs196.card_abs_prod_le_lem] at h1
    rw [Fintype.card_subtype]
    have h_card_lt_hyp_18 : (0 : ℝ) < Fintype.card (convexMeasureDef_696 w.D N) := by exact_mod_cast h_cont_hyp_36
    have h_card_lt_hyp_30 : (0 : ℝ) < Fintype.card φ.range := by exact_mod_cast h_eq_hyp_666
    rw [div_eq_div_iff h_card_lt_hyp_18.ne' h_card_lt_hyp_30.ne', one_mul] at h1
    norm_cast at h1
    convert h1 using 3
    ext a
    simp only [Finset.mem_filter]
  set m := Fintype.card (convexMeasureDef_696 w.D N) / Fintype.card φ.range with h_step_hyp_22828
  have hm : ∀ d, Fintype.card {a // f a = d} = m := fun d => Nat.eq_div_of_mul_eq_left h_eq_hyp_666.ne' (h_step_hyp_26934 d)
  let e : ∀ d, {a // f a = d} ≃ Fin m := fun d => Fintype.equivFinOfCardEq (hm d)
  let Φ : convexMeasureDef_696 w.D N ≃ φ.range × Fin m :=
    (Equiv.sigmaFiberEquiv f).symm.trans ((Equiv.sigmaCongrRight e).trans (Equiv.sigmaEquivProd _ (Fin m)))
  have hΦ : ∀ a, (Φ a).1 = f a := fun a => rfl
  set R : towerBound → Fin m := fun ω => (Φ (X ω)).2 with h_eq_hyp_7114
  have hp : mvpoly_poly_eq_lem_28 E R = fun ω => Φ (X ω) := by
    funext ω
    exact Prod.ext (hΦ (X ω)).symm rfl
  have hu : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 E R) := by
    rw [hp]
    exact CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hX Φ
  obtain ⟨-, hR, h_le_hyp_1800⟩ := convex_measure_iff_lem_102.1 hu
  refine ⟨m, R, hR, ?_, ?_, ?_⟩
  · refine h_le_hyp_1800.mono ?_ (core_arithmetic_eq_lem_17244 R)
    intro ω ω' h
    rw [h_step_hyp_17380, h_step_hyp_17380, h]
  · ext ω ω'
    rw [Setoid.ker_def, Setoid.ker_def]
    constructor
    · intro h
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
      apply Φ.injective
      refine Prod.ext ?_ h.2
      rw [hΦ, hΦ]
      apply Subtype.ext
      have := h.1
      rw [h_step_hyp_17380, h_step_hyp_17380] at this
      exact this
    · intro h
      simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq]
      exact ⟨by rw [h_step_hyp_17380, h_step_hyp_17380]; simp only [E, h], by simp only [h_eq_hyp_7114, h]⟩
  · have h1 : m ≤ Fintype.card (convexMeasureDef_696 w.D N) := Nat.div_le_self _ _
    have h2 : Fintype.card (convexMeasureDef_696 w.D N) = N ^ Fintype.card w.D := by
      rw [Fintype.card_fun, ZMod.card]
    rw [h2] at h1
    exact_mod_cast h1

end AnalyticZeroFree.Field.Quantitative.PolynomialRingsNs2332.ArtinGaloisNs604
