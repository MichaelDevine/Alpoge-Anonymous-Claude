module

public import Proofs.ArtinGalois.SchemesCurvesNs564ArtinGalois652
public import Proofs.ConvexMeasure.QuantitativeLogExpGalois
public import Proofs.ArtinGalois.SchemesCurvesNs564LogCardLePart3
public import Proofs.ArtinGalois.ArtinGaloisNs1888ArtinGaloisEq
public import Proofs.ArtinGalois.SchemesCurvesNs564Sqrt2
public import Proofs.ArtinGalois.ArtinGaloisNs1998CombinatoricsGraph
public import Proofs.ArtinGalois.ArtinGaloisNs1888CoreArithmeticInj
public import Proofs.ConvexMeasure.MatrixLinearNs370IntegrableIntegralEqPart2
public import Proofs.ConvexMeasure.MatrixLinearNs370DiscrMeasurableEqPart2
public import Proofs.CombinatoricsGraph.CombinatoricsGraphVarNsConeAbsMem326Part2

@[expose] public section

noncomputable section

open scoped NNReal BigOperators NumberField

namespace ArtinDedekindLSeries.ArtinGaloisNs1888.ArtinGaloisNs1998.ArtinGaloisNs1798

open PlacedTensorLiouville PlacedTensorLiouville.MatrixLinearNs370 CoreArithmeticNs3666 AnalyticZeroFree AnalyticZeroFree.Field ArtinDedekindLSeries.SchemesCurvesNs564

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem artin_galois_prop_lem_610 : ∀ inf_place_fld_8 k : ℕ, ∃ k' c : ℕ, ∀ E : SchemesCurvesNs564 L, E.ConvexMeasureSitesNs2 c →
    ∀ {ι κ : Type} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ] (core_arithmetic_eq_lem_17920 : κ → ι) (m q q' : ℕ)
      [NeZero q] [NeZero q'] (X : κ → towerBound → convexMeasureDef_696 E.w.D q) (artinGaloisDef_1172 : ι → towerBound → convexMeasureDef_696 E.w.D q'),
      E.IsArtinGaloisPropPred136 inf_place_fld_8 core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172 →
    ∀ (r : ℕ) (Θ : ι → ConvexMeasureNs884 L) (s : ℝ), (∀ b, ConvexMeasureNs884.ArtinGaloisNs2186 E.g m (Θ b)) → (∀ b, E.ArtinGaloisNs1166 m r (E.Z ^ k')⁻¹ (Θ b)) →
      E.SchemesCurvesNs40 m r q → E.SchemesCurvesNs40 m r q' → (r : ℝ) ≤ E.Z ^ 3 → s ≤ E.A → E.g.β ≤ s → ∀ k₁ : κ,
      tensorLiouvilleDef_126 (E.S.zmodZmodDef (E.ℛ.matrix_linear_exists_lem_470 (Θ (core_arithmetic_eq_lem_17920 k₁)) q (X k₁))) (E.S.zmodZmodDef (core_arithmetic_prop_lem_1546 (Finset.univ.filter fun b => b ≠ core_arithmetic_eq_lem_17920 k₁) (fun b => E.ℛ.matrix_linear_exists_lem_470 (Θ b) q' (artinGaloisDef_1172 b)) ⊞₂
               (s / E.A).toNNReal • E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172)) ≤ (E.Z ^ k)⁻¹ := by
  intro inf_place_fld_8 k
  obtain ⟨k', c₁, h₁⟩ := SchemesCurvesNs564.card_le_lem_1156 (L := L) (inf_place_fld_8 + 2) k
  obtain ⟨c₂, h₂⟩ := ArtinGaloisNs1888.artin_galois_eq_lem_876 (L := L) inf_place_fld_8
  obtain ⟨c₃, h₃⟩ := SchemesCurvesNs564.card_le_lem_46 (L := L) inf_place_fld_8
  obtain ⟨c₄, h₄⟩ := ArtinGaloisNs1998.combinatoricsGraphDef (L := L) inf_place_fld_8
  refine ⟨k', max c₁ (max c₂ (max c₃ c₄)), ?_⟩
  intro E hE ι κ _ _ _ _ core_arithmetic_eq_lem_17920 m q q' _ _ X artinGaloisDef_1172 hF r Θ s h_mem_hyp_1824 h_abs_mem_hyp_16 hS hS' hr hsA _ k₁
  have h_step_hyp_23638 : E.ConvexMeasureSitesNs2 c₁ := hE.mono (le_max_left _ _)
  have h_step_hyp_29610 : E.ConvexMeasureSitesNs2 c₂ := hE.mono ((le_max_left _ _).trans (le_max_right _ _))
  have h_eq_hyp_5152 : E.ConvexMeasureSitesNs2 c₃ := hE.mono (((le_max_left _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have h_ne_zero_hyp_986 : E.ConvexMeasureSitesNs2 c₄ := hE.mono (((le_max_right _ _).trans (le_max_right _ _)).trans (le_max_right _ _))
  have h_ne_zero_hyp_400 := ArtinGaloisNs1888.core_arithmetic_prop_of_inj_lem_2 E core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172 inf_place_fld_8 hF
  obtain ⟨Ê, h_step_hyp_28318, h_step_hyp_8000⟩ := h₂ E h_step_hyp_29610 core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172 hF r hS' k₁
  obtain ⟨hm1, h_mem_hyp_2948, hU, hι, -, h_le_hyp_4384, -, h_le_hyp_10526, h_step_hyp_57378, -, -, -⟩ := id hF
  have hmn : m ≤ E.sc.n := by exact_mod_cast h_mem_hyp_2948.trans E.prop_fld_2272
  have val_fld_588 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.prop_fld_1142
  have h_diff_hyp : (0 : ℝ) < E.Z := lt_of_lt_of_le one_pos val_fld_588
  have val_fld_5822 : (1 : ℝ) ≤ E.sc.T := le_trans (by norm_num) E.sc.artin_galois_le_lem_1846
  have h_le_hyp_2972 : (1 : ℝ) ≤ E.g.β := le_trans (one_le_pow₀ val_fld_5822) E.exp_eventually_lem_18.1.2.2.2.1
  have h_ne_zero_hyp_1368 : (0 : ℝ) < (E.A : ℝ) := by
    rw [SchemesCurvesNs564.A, Real.coe_toNNReal _ (mul_nonneg (by linarith) h_diff_hyp.le)]
    exact mul_pos (by linarith) h_diff_hyp
  have h_step_hyp_18252 : E.ArtinGaloisNs1154 m (Θ (core_arithmetic_eq_lem_17920 k₁)) q := ⟨hm1, hmn, h_mem_hyp_2948, h_mem_hyp_1824 _, h_le_hyp_10526⟩
  have h_step_hyp_30038 : ∀ b, E.ArtinGaloisNs1154 m (Θ b) q' := fun b => ⟨hm1, hmn, h_mem_hyp_2948, h_mem_hyp_1824 b, h_step_hyp_57378⟩
  have h_exp_le_hyp_2 : ∀ b, ArtinGaloisNs2378 E.w E.sc E.matrixDef_284 E.B m (Θ b) := fun b => ⟨hm1, hmn, E.g, E.exp_eventually_lem_18, E.prop_fld_2382, h_mem_hyp_1824 b⟩
  have h_step_hyp_22504 := h₄ E h_ne_zero_hyp_986 core_arithmetic_eq_lem_17920 m q q' X artinGaloisDef_1172 hF Θ s h_mem_hyp_1824 hsA (Θ (core_arithmetic_eq_lem_17920 k₁)) k₁ h_step_hyp_18252
  have hUX : MatrixLinearNs1134 (fun o k => X k o) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_6298 (E := fun o k => X k o) (E' := fun o b => artinGaloisDef_1172 b o) hU
  have h_step_hyp_22230 : MatrixLinearNs1134 (fun o b => artinGaloisDef_1172 b o) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (E := fun o k => X k o) (E' := fun o b => artinGaloisDef_1172 b o) hU
  have h_step_hyp_7792 : MatrixLinearNs1134 (X k₁) := (convex_measure_iff_lem_316.mp hUX).1 k₁
  obtain ⟨h_le_hyp_11880, h_le_hyp_2164⟩ := (convex_measure_iff_lem_316 (E := fun b => artinGaloisDef_1172 b)).1 h_step_hyp_22230
  have h_mem_hyp_3324 : MatrixLinearNs1134 (fun o k => E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k o) :=
    CombinatoricsGraphNs104.convex_measure_eq_lem_7358 (E := fun o b => artinGaloisDef_1172 b o) (E' := fun o k => E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k o) h_ne_zero_hyp_400.1
  set V : towerBound → (κ → convexMeasureDef_696 E.w.D q) × ({b : ι // b ≠ core_arithmetic_eq_lem_17920 k₁} → convexMeasureDef_696 E.w.D q') :=
    fun o => ((fun k' => E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k' o), fun b => artinGaloisDef_1172 b.1 o) with h_step_hyp_56340
  let combinatoricsGraphDef_120 : convexMeasureDef_696 E.w.D q ≃ (Unit → convexMeasureDef_696 E.w.D q) :=
    { toFun := fun x _ => x, invFun := fun f => f (), left_inv := fun _ => rfl,
      right_inv := fun f => funext fun u => by cases u; rfl }
  have matrix_eq_zero_lem_168 : MatrixLinearNs1134 (fun o (_ : Unit) => X k₁ o) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_step_hyp_7792 combinatoricsGraphDef_120
  let h_step_hyp_29186 : convexMeasureDef_696 E.w.D (E.P ^ r) × ((κ → convexMeasureDef_696 E.w.D q) × ({b : ι // b ≠ core_arithmetic_eq_lem_17920 k₁} → convexMeasureDef_696 E.w.D q')) ≃
      (Unit → convexMeasureDef_696 E.w.D (E.P ^ r)) × ((κ → convexMeasureDef_696 E.w.D q) × ({b : ι // b ≠ core_arithmetic_eq_lem_17920 k₁} → convexMeasureDef_696 E.w.D q')) :=
    Equiv.prodCongr
      { toFun := fun x _ => x, invFun := fun f => f (), left_inv := fun _ => rfl,
        right_inv := fun f => funext fun u => by cases u; rfl } (Equiv.refl _)
  have hUV : MatrixLinearNs1134 (fun o => ((fun _ : Unit => Ê o), V o)) := CombinatoricsGraphNs104.convex_measure_eq_lem_4042 h_step_hyp_28318 h_step_hyp_29186
  haveI := E.w.toExt.artin_galois_eq_lem_1964
  obtain ⟨𝒦, hK, h_step_hyp_17542, -⟩ := convex_measure_mem_lem_294 (W := E.w.W) h_le_hyp_2164 (x := fun b => E.ℛ.matrix_linear_exists_lem_470 (Θ b) q' (artinGaloisDef_1172 b))
    (fun b => ⟨E.ℛ.coreArithmeticDef_824 _ (h_exp_le_hyp_2 b) h_step_hyp_57378 (h_le_hyp_11880 b), E.ℛ.fix _ (h_exp_le_hyp_2 b) h_step_hyp_57378 (h_le_hyp_11880 b)⟩)
  have mvpoly_poly_coeff_eq_lem_106 : (Finset.univ : Finset {b : ι // b ≠ core_arithmetic_eq_lem_17920 k₁}).map (Function.Embedding.subtype _) =
      Finset.univ.filter fun b => b ≠ core_arithmetic_eq_lem_17920 k₁ := by
    ext b; simp
  have hsub : core_arithmetic_prop_lem_1546 (Finset.univ : Finset {b : ι // b ≠ core_arithmetic_eq_lem_17920 k₁}) (fun i => E.ℛ.matrix_linear_exists_lem_470 (Θ i.1) q' (artinGaloisDef_1172 i.1)) =
      core_arithmetic_prop_lem_1546 (Finset.univ.filter fun b => b ≠ core_arithmetic_eq_lem_17920 k₁) (fun b => E.ℛ.matrix_linear_exists_lem_470 (Θ b) q' (artinGaloisDef_1172 b)) := by
    rw [← mvpoly_poly_coeff_eq_lem_106, CombinatoricsGraphVarNs.core_arithmetic_eq_lem_5520 hK (Function.Embedding.subtype _) (fun i _ => h_step_hyp_17542 _)]
    rfl
  have hcard : Real.log (Fintype.card (κ → convexMeasureDef_696 E.w.D q)) = E.logCardDef_2 κ q := by
    rw [ArtinDedekindLSeries.SchemesCurvesNs564.logCardDef_2]
    simp only [Fintype.card_fun, ZMod.card, Nat.cast_pow, Real.log_pow]
    ring
  have h_log_le_hyp_1004 : Real.log (Fintype.card (κ → convexMeasureDef_696 E.w.D q)) ≤ E.Z ^ inf_place_fld_8 := hcard.trans_le h_le_hyp_4384
  have h_card_hyp_56 : (Fintype.card {b : ι // b ≠ core_arithmetic_eq_lem_17920 k₁} : ℝ) ≤ E.Z ^ inf_place_fld_8 :=
    le_trans (by exact_mod_cast Fintype.card_subtype_le _) hι
  have core_arithmetic_eq_lem_1284 : (s / (E.A : ℝ)).toNNReal ≤ 1 := Real.toNNReal_le_one.2 ((div_le_one h_ne_zero_hyp_1368).2 hsA)
  have h_ne_hyp_258 : E.CoreArithmeticNs236 (core_arithmetic_prop_lem_1546 (Finset.univ.filter fun b => b ≠ core_arithmetic_eq_lem_17920 k₁) (fun b => E.ℛ.matrix_linear_exists_lem_470 (Θ b) q' (artinGaloisDef_1172 b)) ⊞₂
      (s / E.A).toNNReal • E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172) := by
    have h := h₃ E h_eq_hyp_5152 (ν := {b : ι // b ≠ core_arithmetic_eq_lem_17920 k₁}) (μ := Unit) m (fun b => Θ b.1) (fun _ => q')
      (fun b => artinGaloisDef_1172 b.1) (fun _ => κ → convexMeasureDef_696 E.w.D q) (fun _ o k => E.artinGaloisDef_652 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172 k o) (fun _ => 1)
      (fun _ => (s / (E.A : ℝ)).toNNReal) h_card_hyp_56
      (by simp only [Fintype.card_unit, Nat.cast_one]; exact one_le_pow₀ val_fld_588)
      (fun b => h_step_hyp_30038 b.1) (fun b => h_le_hyp_11880 b.1) (fun _ => h_mem_hyp_3324) (fun _ => h_log_le_hyp_1004) (fun _ => le_rfl) (fun _ => core_arithmetic_eq_lem_1284)
    rw [← hsub]
    simpa [Finset.univ_unique, SchemesCurvesNs564.artinGaloisDef_1362] using h
  have h_step_hyp_43712 : ConvexMeasureConeNs2 V (core_arithmetic_prop_lem_1546 (Finset.univ.filter fun b => b ≠ core_arithmetic_eq_lem_17920 k₁) (fun b => E.ℛ.matrix_linear_exists_lem_470 (Θ b) q' (artinGaloisDef_1172 b)) ⊞₂
      (s / E.A).toNNReal • E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172) := by
    have hb : ConvexMeasureConeNs2 V (core_arithmetic_prop_lem_1546 (Finset.univ.filter fun b => b ≠ core_arithmetic_eq_lem_17920 k₁) (fun b => E.ℛ.matrix_linear_exists_lem_470 (Θ b) q' (artinGaloisDef_1172 b))) :=
      (closed_abs_eq_lem_2 V).1.core_arithmetic_prop_lem_1546 fun b hb => ConvexMeasureConeNs2.mono (E.ℛ.fix (artinGaloisDef_1172 b) (h_exp_le_hyp_2 b) h_step_hyp_57378 (h_le_hyp_11880 b)) fun ω ω' h =>
        congrFun (congrArg Prod.snd h) ⟨b, (Finset.mem_filter.1 hb).2⟩
    have hA : ConvexMeasureConeNs2 V (E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172) := ConvexMeasureConeNs2.mono (convex_measure_eq_lem_6708 h_mem_hyp_3324.1) fun ω ω' h => congrArg Prod.fst h
    exact (closed_abs_eq_lem_2 V).1.box _ hb _ ((closed_abs_eq_lem_2 V).1.smul _ _ hA)
  have hres := h₁ E h_step_hyp_23638 (ν := Unit) m r (fun _ => Θ (core_arithmetic_eq_lem_17920 k₁)) (fun _ => q) (fun _ => X k₁) (fun _ => Ê) V
    (core_arithmetic_prop_lem_1546 (Finset.univ.filter fun b => b ≠ core_arithmetic_eq_lem_17920 k₁) (fun b => E.ℛ.matrix_linear_exists_lem_470 (Θ b) q' (artinGaloisDef_1172 b)) ⊞₂
      (s / E.A).toNNReal • E.artinGaloisDef_1362 core_arithmetic_eq_lem_17920 X artinGaloisDef_1172)
    (by simp only [Fintype.card_unit, Nat.cast_one]; exact one_le_pow₀ val_fld_588) h_mem_hyp_2948 hr (fun _ => h_step_hyp_18252)
    (fun _ => h_abs_mem_hyp_16 _) (fun _ => hS) matrix_eq_zero_lem_168 hUV (fun _ => h_step_hyp_8000) h_ne_hyp_258 h_step_hyp_22504.2.2.2.2.2 h_step_hyp_43712
  have hsum : E.artinGaloisDef_332 (fun _ : Unit => Θ (core_arithmetic_eq_lem_17920 k₁)) (fun _ => q) (fun _ => X k₁) = E.ℛ.matrix_linear_exists_lem_470 (Θ (core_arithmetic_eq_lem_17920 k₁)) q (X k₁) := by
    simp [SchemesCurvesNs564.artinGaloisDef_332, Finset.univ_unique]
  rw [hsum] at hres
  exact hres

end ArtinDedekindLSeries.ArtinGaloisNs1888.ArtinGaloisNs1998.ArtinGaloisNs1798

end
