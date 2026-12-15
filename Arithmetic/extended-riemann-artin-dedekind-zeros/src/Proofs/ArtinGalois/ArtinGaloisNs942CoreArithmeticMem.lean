module

public import Proofs.ArtinGalois.ArtinGaloisNs942MatrixLinearNs2588
public import Proofs.ArtinGalois.ArtinGaloisNs2948ArtinGaloisEqPart2
public import Proofs.ConvexMeasure.ArtinGaloisNs776ConvexMeasureLe
public import Proofs.ConvexMeasure.ConvexMeasureNs878ConvexMeasureBijPart2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942
open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 CoreArithmeticNs176 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.Local2.CoreArithmeticNs3248 CombinatoricsGraphNs104

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

namespace ArtinGaloisNs1406

theorem core_arithmetic_mem_lem_1108 {X : Type} [MetricSpace X] [CoreArithmeticNs3666 X] [CoreArithmeticNs176 X] {𝒦 : Set X} (h : ConvexMeasureConeNs22 𝒦) {σ : Type}
    (u : σ → X) : ∀ l : List σ, (∀ i ∈ l, u i ∈ 𝒦) → (l.map u).foldr (· ⊞₂ ·) 0 ∈ 𝒦
  | [], _ => h.zero
  | a :: l, hl => h.box _ (hl a List.mem_cons_self) _
      (core_arithmetic_mem_lem_1108 h u l fun i hi => hl i (List.mem_cons_of_mem _ hi))

section CoreArithmeticNs2822

variable {S : CoreArithmeticNs3722} {D : Type} [Fintype D] [DecidableEq D]

theorem abs_eq_lem_6 (X : CoreArithmeticNs2822 S D) {ω ω' : towerBound} (h0 : X.IsAbsLePred26 ω = X.IsAbsLePred26 ω') (h1 : X.V ω = X.V ω')
    (h2 : X.A ω = X.A ω') : ∀ j, X.T j ω = X.T j ω'
  | 0 => by funext c; simp [CoreArithmeticNs2822.T, h0]
  | j + 1 => by
    have ih := abs_eq_lem_6 X h0 h1 h2 j
    have ha : X.IsAbsEqZeroPred22 j ω = X.IsAbsEqZeroPred22 j ω' := by funext c; simp [CoreArithmeticNs2822.IsAbsEqZeroPred22, h1, h2]
    funext c
    simp only [CoreArithmeticNs2822.T]
    rw [ih, ha]

theorem artin_galois_eq_lem_3944 (X : CoreArithmeticNs2822 S D) {ω ω' : towerBound} (h0 : X.IsAbsLePred26 ω = X.IsAbsLePred26 ω') (h1 : X.V ω = X.V ω')
    (h2 : X.A ω = X.A ω') (j : ℕ) : X.X' j ω = X.X' j ω' := by
  have hX : ∀ i, X.X i ω = X.X i ω' := by
    intro i
    have ha : X.IsAbsEqZeroPred22 i ω = X.IsAbsEqZeroPred22 i ω' := by funext c; simp [CoreArithmeticNs2822.IsAbsEqZeroPred22, h1, h2]
    funext c
    simp only [CoreArithmeticNs2822.X]
    rw [ha, abs_eq_lem_6 X h0 h1 h2 i]
  funext c
  simp only [CoreArithmeticNs2822.X']
  rw [hX j, hX (j + 1)]

def IsCombinatoricsGraphLtPred14 (X : CoreArithmeticNs2822 S D) (k : Fin S.r) :=
  mvpoly_poly_eq_lem_28 (mvpoly_poly_eq_lem_28 X.IsAbsLePred26 (mvpoly_poly_eq_lem_28 X.V X.A)) fun ω (j : {j : Fin S.r // j ≠ k}) => X.U ω j.1

theorem artin_galois_eq_lem_7330 (X : CoreArithmeticNs2822 S D) (k : Fin S.r) : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 (fun ω => X.U ω k) (IsCombinatoricsGraphLtPred14 X k)) := by
  have hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 X.IsAbsLePred26 (mvpoly_poly_eq_lem_28 X.V (mvpoly_poly_eq_lem_28 X.A X.U))) := X.deriv_norm_eventually_lem
  have key := ConvexMeasureNs878.convex_measure_prop_of_bij_lem_18 hU
    (f := fun x => (x.2.2.2 k, ((x.1, x.2.1, x.2.2.1), fun j : {j : Fin S.r // j ≠ k} => x.2.2.2 j.1)))
  refine key ⟨?_, ?_⟩
  · rintro ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ h
    simp only [Prod.mk.injEq] at h
    obtain ⟨hk, ⟨rfl, rfl, rfl⟩, hd⟩ := h
    have h_diff_on_diff_hyp_6 : d = d' := by
      funext j
      by_cases hj : j = k
      · subst hj; exact hk
      · exact congrFun hd ⟨j, hj⟩
    rw [h_diff_on_diff_hyp_6]
  · rintro ⟨u, ⟨a, b, c⟩, d⟩
    refine ⟨(a, b, c, fun j => if hj : j = k then u else d ⟨j, hj⟩), ?_⟩
    refine Prod.ext ?_ (Prod.ext rfl ?_)
    · simp
    · funext j
      simp [j.2]

theorem artin_galois_eq_lem_5196 (X : CoreArithmeticNs2822 S D) {j k : Fin S.r} (hj : j ≠ k) : IsConvexMeasureEqPred184 (fun ω => X.U ω j) (IsCombinatoricsGraphLtPred14 X k) := by
  intro ω ω' h
  simp only [IsCombinatoricsGraphLtPred14, mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
  exact congrFun h.2 ⟨j, hj⟩

theorem artin_galois_eq_lem_5976 (X : CoreArithmeticNs2822 S D) (k : Fin S.r) (j : ℕ) : IsConvexMeasureEqPred184 (X.X' j) (IsCombinatoricsGraphLtPred14 X k) := by
  intro ω ω' h
  simp only [IsCombinatoricsGraphLtPred14, mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
  exact artin_galois_eq_lem_3944 X h.1.1 h.1.2.1 h.1.2.2 j

theorem artin_galois_eq_lem_4222 (X : CoreArithmeticNs2822 S D) (k : Fin S.r) : IsConvexMeasureEqPred184 (mvpoly_poly_eq_lem_28 X.IsAbsLePred26 X.V) (IsCombinatoricsGraphLtPred14 X k) := by
  intro ω ω' h
  simp only [IsCombinatoricsGraphLtPred14, mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
  simp only [mvpoly_poly_eq_lem_28, h.1.1, h.1.2.1]

theorem artin_galois_eq_lem_5868 (X : CoreArithmeticNs2822 S D) (k : Fin S.r) : IsConvexMeasureEqPred184 (fun ω => X.U ω k) (mvpoly_poly_eq_lem_28 X.A X.U) := by
  intro ω ω' h
  simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
  simp only [h.2]

end CoreArithmeticNs2822

variable {E : SchemesCurvesNs564 L}

theorem artin_galois_eq_lem_1480 (F : E.ArtinGaloisNs662) :
    E.S.b F.B (E.S.nu_2 ((artinGaloisDef_738 F ⊞₂ F.artinGaloisDef_1102) ⊞₂ artinGaloisDef_552 F)) = E.S.b F.B (E.S.nu_2 (artinGaloisDef_738 F ⊞₂ F.artinGaloisDef_1102)) := by
  have hU : MatrixLinearNs1134 (mvpoly_poly_eq_lem_28 F.X.IsAbsLePred26 (mvpoly_poly_eq_lem_28 F.X.V (mvpoly_poly_eq_lem_28 F.X.A F.X.U))) := F.X.deriv_norm_eventually_lem
  obtain ⟨h_le_hyp_14208, h_step_hyp_7532, h_step_hyp_33824⟩ := convex_measure_iff_lem_102.1 hU
  obtain ⟨hV, hAU, h_step_hyp_50482⟩ := convex_measure_iff_lem_102.1 h_step_hyp_7532
  obtain ⟨-, h_step_hyp_31472, -⟩ := convex_measure_iff_lem_102.1 hAU
  have h_step_hyp_23772 : PlacedTensorLiouville.MatrixLinearNs370.Indep (mvpoly_poly_eq_lem_28 F.X.IsAbsLePred26 F.X.V) (mvpoly_poly_eq_lem_28 F.X.A F.X.U) := (Indep.convex_measure_eq_lem_18 h_step_hyp_33824 h_step_hyp_50482).1
  have h_eq_hyp_1366 : ∀ j : Fin F.S.r, MatrixLinearNs1134 fun ω => F.X.U ω j :=
    ((convex_measure_iff_lem_316 (E := fun j ω => F.X.U ω j)).1 h_step_hyp_31472).1
  have hLU : ∀ j : Fin F.S.r, Loc fun ω => F.X.U ω j := fun j => (h_eq_hyp_1366 j).1
  have h_step_hyp_26240 : ∀ j : ℕ, Loc (F.X.X' j) := by
    intro j
    refine hU.1.convex_measure_eq_lem_7476 ?_
    intro ω ω' h
    simp only [mvpoly_poly_eq_lem_28, Prod.mk.injEq] at h
    exact artin_galois_eq_lem_3944 F.X h.1 h.2.1 h.2.2.1 j
  have h_step_hyp_61424 : MatrixLinearNs1134 (F.X.X 0) := by
    have h0 := F.X.matrix_linear_eq_of_zmod_lem_106 0 (Nat.zero_le _)
    have h1 := (convex_measure_iff_lem_102.1 (convex_measure_iff_lem_102.1 h0).2.1).1
    exact (convex_measure_iff_lem_316.1 h1).1 ⟨0, Nat.succ_pos _⟩
  have h_eq_hyp_1204 : ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B F.m (E.convex_measure_ne_zero_lem_166 F.v) :=
    ⟨F.artin_galois_le_lem_3760.1, F.artin_galois_le_lem_3760.2.1, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, F.artin_galois_le_lem_3760.2.2.2.1⟩
  have hBN : ConvexMeasureConeNs14 F.B := E.ℛ.coreArithmeticDef_824 (F.X.X 0) h_eq_hyp_1204 F.artin_galois_le_lem_3760.2.2.2.2 h_step_hyp_61424
  have core_arithmetic_eq_lem_21894 : ConvexMeasureConeNs2 (mvpoly_poly_eq_lem_28 F.X.IsAbsLePred26 F.X.V) F.B :=
    ConvexMeasureConeNs2.mono (E.ℛ.fix (F.X.X 0) h_eq_hyp_1204 F.artin_galois_le_lem_3760.2.2.2.2 h_step_hyp_61424) (ArtinGaloisNs2948.artin_galois_prop_lem_2276 F.X)
  have h_le_hyp_2026 := Ext.convex_measure_prop_lem_88 E.w.toExt
  have h_step_hyp_2094 : ConvexMeasureConeNs22 {x : E.w.W.M.F | ConvexMeasureConeNs14 x} := ⟨by
      have h0 := convex_measure_eq_lem_3042 (W := E.w.W) (Loc.convex_measure_eq_lem_7476 h_le_hyp_14208.1 (Z' := fun _ : towerBound => ()) (fun _ _ _ => rfl))
      rwa [convex_measure_eq_zero_lem_312] at h0, fun c x hx => h_le_hyp_2026.2.2 c x hx, fun x hx y hy => h_le_hyp_2026.2.1 x y hx hy⟩
  have h_step_hyp_13944 : ∀ j : Fin F.S.r, ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B F.m' (F.e j) := fun j =>
    ⟨le_trans F.prop_fld_1336 F.combinatorics_graph_le_lem_680, F.prop_fld_2122, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, ArtinGaloisNs1214.ArtinGaloisNs776.convex_measure_le_lem_2688 F j⟩
  have h_mem_hyp_1210 : ∀ j : Fin F.S.r, ConvexMeasureConeNs14 (E.ℛ.matrix_linear_exists_lem_470 (F.e j) F.S.IsDetNormEqPred fun ω => F.X.U ω j) := fun j =>
    E.ℛ.coreArithmeticDef_824 _ (h_step_hyp_13944 j) F.val_fld_1712 (h_eq_hyp_1366 j)
  have h_step_hyp_53930 : ∀ j : Fin F.S.r, ConvexMeasureConeNs2 (fun ω => F.X.U ω j) (E.ℛ.matrix_linear_exists_lem_470 (F.e j) F.S.IsDetNormEqPred fun ω => F.X.U ω j) := fun j =>
    E.ℛ.fix _ (h_step_hyp_13944 j) F.val_fld_1712 (h_eq_hyp_1366 j)
  have h_step_hyp_16148 : ConvexMeasureConeNs14 (artinGaloisDef_738 F ⊞₂ F.artinGaloisDef_1102) :=
    h_step_hyp_2094.box _ (h_step_hyp_2094.smul _ _ (h_step_hyp_2094.core_arithmetic_prop_lem_1546 fun j _ => h_mem_hyp_1210 j)) _
      (h_step_hyp_2094.core_arithmetic_prop_lem_1546 fun j _ => h_step_hyp_2094.smul _ _ (convex_measure_eq_lem_3042 (h_step_hyp_26240 j)))
  have : E.w.W.IsDense := Ext.artin_galois_eq_lem_1964 E.w.toExt
  have card_le_lem_1152 : ∀ l : List (Fin F.S.r), l.Nodup →
      E.S.b F.B (E.S.nu_2 ((artinGaloisDef_738 F ⊞₂ F.artinGaloisDef_1102) ⊞₂
        (l.map fun (j : Fin F.S.r) => (F.σ j).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W fun ω => F.X.U ω j).foldr (· ⊞₂ ·) 0)) =
      E.S.b F.B (E.S.nu_2 (artinGaloisDef_738 F ⊞₂ F.artinGaloisDef_1102)) := by
    intro l
    induction l with
    | nil => intro _; simp only [List.map_nil, List.foldr_nil, convex_measure_eq_lem_2852]
    | cons k t ih =>
      intro hl
      obtain ⟨hk, ht⟩ := List.nodup_cons.1 hl
      have ih := ih ht
      simp only [List.map_cons, List.foldr_cons]
      by_cases hσ : (F.σ k).toNNReal = 0
      · rw [hσ, ArtinGaloisNs2948.artin_galois_eq_zero_lem_798, convex_measure_eq_lem_2438]
        exact ih
      have h_step_hyp_18170 := artin_galois_eq_lem_7330 F.X k
      obtain ⟨u', hu', h_eq_hyp_3362, h_step_hyp_48446, h_le_hyp_13218⟩ := ArtinDedekindLSeries.ConvexMeasureIncNs.core_arithmetic_eq_lem_19906 (h := E.w.toConvexMeasureReductionNs) h_step_hyp_18170 (F.σ k).toNNReal
      have hu : Quantitative.CoreArithmeticNs3832 E.w.toConvexMeasureReductionNs ((F.σ k).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W fun ω => F.X.U ω k) :=
        ⟨(ConvexMeasureNs406.F (Setoid.ker fun ω => F.X.U ω k)).tensorLiouvilleDef_6 (F.σ k).toNNReal,
          convex_measure_eq_lem_7592.scale (convex_measure_eq_lem_3392 (h_eq_hyp_1366 k).1)
            (lt_of_le_of_ne (F.σ k).toNNReal.2 (Ne.symm (by exact_mod_cast hσ))),
          E.w.W.scale _ _ hσ (convex_measure_eq_lem_3392 (h_eq_hyp_1366 k).1)⟩
      have h_eq_hyp_6646 := (closed_abs_eq_lem_2 (X := E.w.W.M.F) (IsCombinatoricsGraphLtPred14 F.X k)).1
      have hK : ConvexMeasureConeNs22 {y : E.w.W.M.F | FilteredRingGrading.WittSubspacePointsNs4 ((F.σ k).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W fun ω => F.X.U ω k) u' y} :=
        ⟨h_le_hyp_13218 0 h_step_hyp_2094.zero h_eq_hyp_6646.zero, fun c x hx => h_eq_hyp_3362.convex_measure_eq_lem_3316 hx c,
          fun x hx y hy => h_eq_hyp_3362.convex_measure_eq_lem_6714 hx hy⟩
      have h_ne_zero_hyp_1380 : FilteredRingGrading.WittSubspacePointsNs4 ((F.σ k).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W fun ω => F.X.U ω k) u' (artinGaloisDef_738 F ⊞₂ F.artinGaloisDef_1102) := by
        refine hK.box _ (hK.smul _ _ (hK.core_arithmetic_prop_lem_1546 fun j _ => ?_)) _ (hK.core_arithmetic_prop_lem_1546 fun j _ => ?_)
        · by_cases hj : j = k
          · rw [hj]; exact h_step_hyp_48446 _ (h_step_hyp_53930 k)
          · exact h_le_hyp_13218 _ (h_mem_hyp_1210 j) (ConvexMeasureConeNs2.mono (h_step_hyp_53930 j) (artin_galois_eq_lem_5196 F.X hj))
        · exact h_le_hyp_13218 _ (h_step_hyp_2094.smul _ _ (convex_measure_eq_lem_3042 (h_step_hyp_26240 j)))
            (h_eq_hyp_6646.smul _ _ (ConvexMeasureConeNs2.mono (convex_measure_eq_lem_6708 (h_step_hyp_26240 j)) (artin_galois_eq_lem_5976 F.X k j)))
      have hTK : FilteredRingGrading.WittSubspacePointsNs4 ((F.σ k).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W fun ω => F.X.U ω k) u'
          ((t.map fun (j : Fin F.S.r) => (F.σ j).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W fun ω => F.X.U ω j).foldr (· ⊞₂ ·) 0) := by
        refine core_arithmetic_mem_lem_1108 hK _ t fun j hj => ?_
        have hjk : j ≠ k := fun h => hk (h ▸ hj)
        exact h_le_hyp_13218 _ (h_step_hyp_2094.smul _ _ (convex_measure_eq_lem_3042 (hLU j)))
          (h_eq_hyp_6646.smul _ _ (ConvexMeasureConeNs2.mono (convex_measure_eq_lem_6708 (hLU j)) (artin_galois_eq_lem_5196 F.X hjk)))
      have h_le_hyp_10528 : ConvexMeasureConeNs14 ((t.map fun (j : Fin F.S.r) => (F.σ j).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W fun ω => F.X.U ω j).foldr (· ⊞₂ ·) 0) :=
        core_arithmetic_mem_lem_1108 h_step_hyp_2094 _ t fun j _ => h_step_hyp_2094.smul _ _ (convex_measure_eq_lem_3042 (hLU j))
      have h_step_hyp_16150 : ConvexMeasureConeNs14 ((artinGaloisDef_738 F ⊞₂ F.artinGaloisDef_1102) ⊞₂
          (t.map fun (j : Fin F.S.r) => (F.σ j).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W fun ω => F.X.U ω j).foldr (· ⊞₂ ·) 0) :=
        h_step_hyp_2094.box _ h_step_hyp_16148 _ h_le_hyp_10528
      have hBK : FilteredRingGrading.WittSubspacePointsNs4 ((F.σ k).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W fun ω => F.X.U ω k) u' F.B :=
        h_le_hyp_13218 _ hBN (ConvexMeasureConeNs2.mono core_arithmetic_eq_lem_21894 (artin_galois_eq_lem_4222 F.X k))
      have h_step_hyp_1898 : PlacedTensorLiouville.MatrixLinearNs370.Indep (mvpoly_poly_eq_lem_28 F.X.IsAbsLePred26 F.X.V) fun ω => F.X.U ω k :=
        h_step_hyp_23772.mono (core_arithmetic_eq_lem_17244 _) (artin_galois_eq_lem_5868 F.X k)
      have hip : tensorLiouvilleDef_126 F.B ((F.σ k).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W fun ω => F.X.U ω k) = 0 := by
        rw [CoreArithmeticNs2318.convex_measure_eq_lem_5064, (convex_measure_eq_zero_lem_106 h_step_hyp_1898 core_arithmetic_eq_lem_21894).2, mul_zero]
      rw [convex_measure_eq_lem_5090 ((F.σ k).toNNReal • IsMvpolyPolyIdealEqZeroPred12 E.w.W fun ω => F.X.U ω k), ← h_eq_hyp_3362.convex_measure_eq_lem_1594 h_ne_zero_hyp_1380 hTK,
        ArtinDedekindLSeries.ConvexMeasureIncNs.core_arithmetic_le_lem_2494 E.S hu hu' h_eq_hyp_3362 (h_eq_hyp_3362.convex_measure_eq_lem_6714 h_ne_zero_hyp_1380 hTK) hBK h_step_hyp_16150.integrable_integral_eq_of_tendsto_lem hBN.integrable_integral_eq_of_tendsto_lem, hip, add_zero]
      exact ih
  exact card_le_lem_1152 _ (Finset.nodup_toList _)

end ArtinGaloisNs1406

theorem artin_galois_le_lem_3458 (hH : Quantitative.IsExpGaloisExistsPred L) : ∀ k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ F : E.ArtinGaloisNs662, E.ArtinGaloisNs1166 F.m F.r (E.Z ^ k')⁻¹ (E.convex_measure_ne_zero_lem_166 F.v) →
      E.S.b F.B (E.S.nu_2 ((ArtinGaloisNs942.artinGaloisDef_738 F ⊞₂ F.artinGaloisDef_1102) ⊞₂ ArtinGaloisNs942.artinGaloisDef_552 F)) - E.g.β * (E.Z ^ k)⁻¹ ≤ E.S.b F.B (E.S.nu_2 (ArtinGaloisNs942.artinGaloisDef_738 F ⊞₂ F.artinGaloisDef_1102)) := by
  intro k
  refine ⟨0, 0, fun E _ F _ => ?_⟩
  rw [ArtinGaloisNs1406.artin_galois_eq_lem_1480 F]
  have hβ := E.g.val_fld_5168
  have IsConvexMeasureExistsPred82 : (100 : ℝ) ≤ E.Z := E.prop_fld_1142
  have h0 : 0 ≤ E.g.β * (E.Z ^ k)⁻¹ := by
    have : 0 < E.Z := by linarith
    positivity
  linarith

end ArtinDedekindLSeries.SchemesCurvesNs564.ArtinGaloisNs942

end
