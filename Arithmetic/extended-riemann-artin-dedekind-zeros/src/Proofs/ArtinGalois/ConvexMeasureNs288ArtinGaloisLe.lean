module
public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois986
public import Proofs.CombinatoricsGraph.CombinatoricsGraphNs508CoreArithmeticEq
public import Proofs.ArtinGalois.ArtinGaloisNs66ArtinGaloisLePart6
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ConvexMeasure.ConvexMeasureNs288DisjointLe12
public import Proofs.ArtinGalois.ArtinGaloisNs1508ArtinGaloisLe
public import Proofs.ArtinGalois.ArtinGaloisNs724ArtinGaloisEq
public import Proofs.ArtinGalois.ArtinGaloisNs724SqrtLe82
public import Proofs.ArtinGalois.ArtinGaloisNs724ArtinGaloisNe

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.ConvexMeasureNs288
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_le_lem_3188 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ (m r : ℕ) (f : SchemesCurvesNs564.ArtinGaloisNs950 L), 1 ≤ m → (m : ℝ) ≤ E.Z → m ≤ E.sc.n → (r : ℝ) ≤ E.Z ^ 3 → E.Chain2 m r f →
      E.IsArtinGaloisLePred38 m r (E.Z ^ k)⁻¹ (E.IsSubmoduleIffPred f) := by
  intro k
  obtain ⟨k', c₁, h_step_hyp_52572⟩ := SchemesCurvesNs564.core_arithmetic_prop_lem_1624 (L := L) 3 k
  obtain ⟨c₂, cF, hIp⟩ := ArtinGaloisNs724.artin_galois_ne_lem_40 hH k'
  obtain ⟨c₃, h_log_hyp_24⟩ := ArtinGaloisNs724.sqrt_le_lem_82 (L := L) k'
  obtain ⟨c₄, hB⟩ := ArtinGaloisNs724.artin_galois_le_lem_186 (L := L) cF
  refine ⟨max (max c₁ c₂) (max c₃ c₄), fun E hE m r f h1 h_mem_hyp_2948 hmn hr hch => ?_⟩
  have h_step_hyp_23638 : E.ConvexMeasureSitesNs2 c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_step_hyp_29610 : E.ConvexMeasureSitesNs2 c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have h_eq_hyp_5152 : E.ConvexMeasureSitesNs2 c₃ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have h_ne_zero_hyp_986 : E.ConvexMeasureSitesNs2 c₄ := hE.mono (le_trans (le_max_right _ _) (le_max_right _ _))
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have hδ : 0 < (E.Z ^ k)⁻¹ := inv_pos.mpr (pow_pos (lt_of_lt_of_le one_pos val_fld_588) _)
  obtain ⟨F, hF, rfl⟩ := hch
  rcases Nat.eq_zero_or_pos r with rfl | hr1
  · intro _ X H _
    have h0 : E.IsSubmoduleIffPred (F 0) = 0 := by
      rw [hF.1]
      funext τ j μ
      simp [SchemesCurvesNs564.IsSubmoduleIffPred]
    simp only [h0, SchemesCurvesNs564.core_arithmetic_le_lem_14, E.ℛ.zero, dist_self]
    exact hδ.le
  · obtain ⟨K⟩ := hB E h_ne_zero_hyp_986 m r F h1 h_mem_hyp_2948 hmn hr1 hr hF
    have hn : K.G.n = r := K.n_eq
    have h_lin_indep_hyp_70 : r ≤ ⌈E.Z ^ 5⌉₊ := by
      have h_step_hyp_20874 : E.Z ^ 3 ≤ E.Z ^ 5 := pow_le_pow_right₀ val_fld_588 (by norm_num)
      exact_mod_cast (hr.trans h_step_hyp_20874).trans (Nat.le_ceil _)
    set A : Fin 2 → towerBound → convexMeasureDef_696 E.w.D E.top := fun j ω =>
      zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) E.top (E.w.artinGaloisDef_1058 1 K.Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.artinGaloisDef_1058 1 (K.H j) ω) with hA
    have h_step_hyp_18170 : ∀ j : Fin 2, MatrixLinearNs1134 fun ω => (K.Ê ω, K.H j ω) := by
      intro j
      have hU := K.deriv_norm_eventually_lem
      fin_cases j
      · exact CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E' := fun ω => (K.H 1 ω, fun k : {k : Fin K.G.n // 1 ≤ k.1} => K.G.X k.1 ω))
          (CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU
            { toFun := fun x => ((x.1, x.2.1), x.2.2), invFun := fun y => (y.1.1, y.1.2, y.2),
              left_inv := fun _ => rfl, right_inv := fun _ => rfl })
      · exact CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E' := fun ω => (K.H 0 ω, fun k : {k : Fin K.G.n // 1 ≤ k.1} => K.G.X k.1 ω))
          (CombinatoricsGraphNs104.convex_measure_eq_lem_4042 hU
            { toFun := fun x => ((x.1, x.2.2.1), (x.2.1, x.2.2.2)),
              invFun := fun y => (y.1.1, y.2.1, y.1.2, y.2.2),
              left_inv := fun _ => rfl, right_inv := fun _ => rfl })
    have hD : ∀ j : Fin 2, MatrixLinearNs1134 (A j) ∧ ∀ ω, E.w.artinGaloisDef_1058 1 (A j) ω =
        E.w.artinGaloisDef_1058 1 K.Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.artinGaloisDef_1058 1 (K.H j) ω :=
      fun j => ArtinGaloisNs724.artin_galois_eq_lem_5218 E h_lin_indep_hyp_70 K.Ê (K.H j) (h_step_hyp_18170 j)
    have h_le_hyp_8424 : ∀ j : Fin 2, card_abs_prod_le_lem (fun ω => E.w.artinGaloisDef_1058 1 (A j) ω ≠
        E.w.artinGaloisDef_1058 1 K.Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.artinGaloisDef_1058 1 (K.H j) ω) ≤ E.sc.τ / 4 := by
      intro j
      have matrix_linear_eq_of_mvpoly_poly_lem_12 : (fun ω => E.w.artinGaloisDef_1058 1 (A j) ω ≠
          E.w.artinGaloisDef_1058 1 K.Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.artinGaloisDef_1058 1 (K.H j) ω) = fun _ => False :=
        funext fun ω => by simp [(hD j).2 ω]
      have h0 : card_abs_prod_le_lem (fun _ : towerBound => False) = 0 := by simp [card_abs_prod_le_lem]
      rw [matrix_linear_eq_of_mvpoly_poly_lem_12, h0]
      exact div_nonneg E.sc.core_arithmetic_lt_lem_244.le (by norm_num)
    have hip : ∀ j : Fin 2, sumDef_634 m (E.IsSubmoduleIffPred (F r)) (E.IsSubmoduleIffPred (F r)) - (E.Z ^ k')⁻¹ ≤
        tensorLiouvilleDef_126 (E.S.zmodZmodDef (ArtinGaloisNs66.artinGaloisDef_1188 E.ℛ K.G K.C.convex_measure_ne_zero_lem_166)) (E.core_arithmetic_le_lem_14 (E.IsSubmoduleIffPred (F r)) E.top (A j)) := by
      intro j
      refine hIp E h_step_hyp_29610 m r F h1 h_mem_hyp_2948 hmn hr1 hr hF cF le_rfl K j (A j) (hD j).1 ?_
      have e : (fun ω => E.w.artinGaloisDef_1058 1 (A j) ω ≠
          E.w.artinGaloisDef_1058 1 (convex_measure_eq_lem_1760 (K.g j) fun ω => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (K.G.M 0) (K.G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 ω)) ω) =
          fun ω => E.w.artinGaloisDef_1058 1 (convex_measure_eq_lem_1760 (K.g j) fun ω => zmodDef_370 (E.w.matrix_linear_eq_of_mvpoly_poly_lem 1) (K.G.M 0) (K.G.matrix_linear_mem_of_mvpoly_poly_lem_134 0 ω)) ω ≠
            E.w.artinGaloisDef_1058 1 K.Ê ω + ((E.P ^ r : ℕ) : 𝓞 L) * E.w.artinGaloisDef_1058 1 (K.H j) ω := by
        funext ω
        rw [(hD j).2 ω, ne_comm]
      rw [e]
      exact K.agree j
    have hpre : ∀ s ≤ r, E.CoreArithmeticNs114 m s F := fun s hs =>
      ⟨hF.1, fun i hi => hF.2.1 i (lt_of_lt_of_le hi hs), fun i hi => hF.2.2 i (le_trans hi hs)⟩
    have h_mem_hyp_1824 : ∀ s ≤ r, ConvexMeasureNs884.ArtinGaloisNs2186 E.g m (E.IsSubmoduleIffPred (F s)) := fun s hs => convex_measure_eq_lem_7096 E ⟨F, hpre s hs, rfl⟩
    have h_step_hyp_23190 : ∀ i : {k : Fin K.G.n // 1 ≤ k.1}, E.ArtinGaloisNs1154 m (K.C.convex_measure_ne_zero_lem_166 (K.G.n - i.1.1)) (K.G.CoreArithmeticNs3984 i.1.1) := by
      intro i
      refine ⟨h1, hmn, h_mem_hyp_2948, ?_, (K.adm i.1.1 i.1.2).1⟩
      rw [K.prop_fld_2302 _ (Nat.sub_le _ _)]
      exact h_mem_hyp_1824 _ (le_trans (Nat.sub_le _ _) hn.le)
    have hcard : (Fintype.card {k : Fin K.G.n // 1 ≤ k.1} : ℝ) ≤ E.Z ^ 3 := by
      refine le_trans ?_ hr
      have hc := Fintype.card_subtype_le (fun k : Fin K.G.n => 1 ≤ k.1)
      rw [Fintype.card_fin] at hc
      exact_mod_cast hc.trans hn.le
    exact h_step_hyp_52572 E h_step_hyp_23638 m r (E.IsSubmoduleIffPred (F r)) (fun i : {k : Fin K.G.n // 1 ≤ k.1} => K.C.convex_measure_ne_zero_lem_166 (K.G.n - i.1.1))
      (fun i => K.G.CoreArithmeticNs3984 i.1.1) (fun i => K.G.X i.1.1) K.Ê (K.H 0) (K.H 1) (A 0) (A 1)
      (E.S.zmodZmodDef (ArtinGaloisNs66.artinGaloisDef_1188 E.ℛ K.G K.C.convex_measure_ne_zero_lem_166)) hcard h1 h_mem_hyp_2948 hmn (h_mem_hyp_1824 r le_rfl) hr h_step_hyp_23190 K.deriv_norm_eventually_lem (hD 0).1 (hD 1).1
      (h_le_hyp_8424 0) (h_le_hyp_8424 1) (h_log_hyp_24 E h_eq_hyp_5152 m r F h1 h_mem_hyp_2948 hmn hr1 hr hF cF K) (hip 0) (hip 1)

end ArtinDedekindLSeries.ConvexMeasureNs288

end
