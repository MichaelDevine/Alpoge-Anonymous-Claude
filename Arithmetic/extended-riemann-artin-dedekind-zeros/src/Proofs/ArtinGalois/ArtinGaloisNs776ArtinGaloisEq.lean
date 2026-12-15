module

public import Proofs.ArtinGalois.ArtinGaloisNs776Spec
import Proofs.CoreArithmetic.ArtinGaloisNs776CoreArithmeticCard

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1214.ArtinGaloisNs776
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L] {E : SchemesCurvesNs564 L}

theorem artin_galois_eq_lem_598 (F : E.ArtinGaloisNs662) {k : ℕ} (hk : k < F.r) :
    MatrixLinearNs1134 fun ω => (F.X.X k ω, T₀ F k ω, F.X.X (k + 1) ω) := by
  have hk' : k < F.S.r := by rw [F.r_eq]; exact hk
  have hfr := F.X.matrix_linear_eq_of_zmod_lem_106 k hk'.le
  have hp : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => (F.X.X k ω, T₀ F k ω, F.X.X (k + 1) ω)) F.X.U) := by
    refine core_arithmetic_prop_of_card_lem_34 hfr (fun ω ω' => ?_) ?_
    · simp only [mvpoly_poly_eq_lem_28, T₀, Prod.mk.injEq]
      constructor
      · rintro ⟨h1, h2, hU⟩
        refine ⟨⟨by simpa using congrFun h2 ⟨0, by omega⟩, ⟨h1, funext fun i => congrFun h2 ⟨i + 2, by omega⟩⟩,
          congrFun h2 ⟨1, by omega⟩⟩, hU⟩
      · rintro ⟨⟨h0, ⟨h1, hh⟩, h_eq_hyp_8490⟩, hU⟩
        refine ⟨h1, funext fun i => ?_, hU⟩
        rcases i with ⟨i, hi⟩
        match i, hi with
        | 0, _ => simpa using h0
        | 1, _ => exact h_eq_hyp_8490
        | i + 2, hi => exact congrFun hh ⟨i, by omega⟩
    · have e1 : (∏ x : Fin (F.S.r + 1 - k), ∏ _c : E.w.D, Fintype.card (ZMod (F.S.N (k + (x : ℕ))))) =
          (∏ _c : E.w.D, Fintype.card (ZMod (F.S.N k))) * (∏ _c : E.w.D, Fintype.card (ZMod (F.S.N (k + 1)))) *
            ∏ x : Fin (F.S.r - k - 1), ∏ _c : E.w.D, Fintype.card (ZMod (F.S.N (k + ((x : ℕ) + 2)))) := by
        rw [show F.S.r + 1 - k = F.S.r - k - 1 + 2 by omega, Fin.prod_univ_succ, Fin.prod_univ_succ]
        simp only [Fin.val_succ, Fin.val_zero, add_zero, zero_add, Nat.reduceAdd, add_assoc]
        ring
      simp only [Fintype.card_prod, Fintype.card_pi, ArtinGaloisStruct514]
      rw [e1]
      ring
  exact CombinatoricsGraphNs104.convex_measure_eq_lem_6298 hp

theorem inj_eq_lem_580 (F : E.ArtinGaloisNs662) {k : ℕ} (hk : k < F.r) : MatrixLinearNs1134 fun ω γ => combinatoricsGraphDef_338 F k γ ω := by
  have h2 : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (T₀ F k) (F.X.X (k + 1))) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (E := F.X.X k) (artin_galois_eq_lem_598 F hk)
  refine core_arithmetic_prop_of_card_lem_34 h2 (fun ω ω' => ?_) ?_
  · simp only [mvpoly_poly_eq_lem_28, T₀, Prod.mk.injEq]
    constructor
    · rintro ⟨⟨ha, hb⟩, hc⟩
      funext γ
      rcases γ with (i | i) | u
      · rw [congrFun (artin_galois_lt_lem_746 F k i) ω, congrFun (artin_galois_lt_lem_746 F k i) ω']; exact congrFun ha i
      · rw [congrFun (artin_galois_eq_lem_5114 F k i) ω, congrFun (artin_galois_eq_lem_5114 F k i) ω']; exact congrFun hb i
      · rw [congrFun (artin_galois_lt_lem_194 F k) ω, congrFun (artin_galois_lt_lem_194 F k) ω']; exact hc
    · intro h
      refine ⟨⟨funext fun i => ?_, funext fun i => ?_⟩, ?_⟩
      · have := congrFun h (.inl (.inl i))
        rw [congrFun (artin_galois_lt_lem_746 F k i) ω, congrFun (artin_galois_lt_lem_746 F k i) ω'] at this
        exact this
      · have := congrFun h (.inl (.inr i))
        rw [congrFun (artin_galois_eq_lem_5114 F k i) ω, congrFun (artin_galois_eq_lem_5114 F k i) ω'] at this
        exact this
      · have := congrFun h (.inr ())
        rw [congrFun (artin_galois_lt_lem_194 F k) ω, congrFun (artin_galois_lt_lem_194 F k) ω'] at this
        exact this
  · simp only [Fintype.card_prod, Fintype.card_pi, Fintype.prod_sum_type, Fintype.prod_unique, ArtinGaloisStruct514]
    rfl

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs1214.ArtinGaloisNs776

end
