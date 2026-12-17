module

public import Proofs.Measure.MeasureGaloisNumberField221
public import Proofs.Measure.MeasureGaloisNumberFieldEq95
public import Proofs.Measure.MeasureGaloisNumberFieldLe39
public import Proofs.Measure.MeasureGaloisNumberFieldEq5
public import Proofs.Measure.MeasurableMeasureIntegrableEq32
public import Proofs.Measure.MeasureGaloisNumberFieldLe125
public import Proofs.Measure.MeasureGaloisNumberFieldEq
public import Proofs.Metric.ZmodDistLogLe8
public import Proofs.Measure.MeasureFilterDistEqZero4

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs3204
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_258 (hH : AuxNs305.expNnrealDef_4 L) : ∀ κ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ F : E.AuxNs6642, (F.M : ℝ) ≤ E.Z ^ κ → ∀ X₀ : aux_sym_1797 → aux_sym_8728 E.w.D F.q,
      AuxNs2909 (fun ω => (X₀ ω, fun k => F.aux_sym_2741 k ω)) →
      E.S.b (auxDef_1587 F X₀) (E.auxDef_4623 (E.ℛ.aux_sym_3555 F.aux_decl_54 F.q X₀ ⊞₂ finsetDef_124 F)) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (auxDef_1587 F X₀) (E.auxDef_4623 (auxDef_3906 F X₀)) := by
  intro κ k
  obtain ⟨c₁, hc₁⟩ := AuxNs6324.aux_lem_3488 (L := L)
  obtain ⟨c₂, hc₂⟩ := AuxNs6324.aux_le_lem_6440 (L := L) κ
  refine ⟨c₁ + c₂ + κ + k + 8, ?_⟩
  intro E hE F hM X₀ hU
  classical
  have hcR : c₁ + c₂ + κ + k + 8 ≤ E.aux_sym_2847 := hE.1
  have hZc : E.Z ^ (c₁ + c₂ + κ + k + 8) ≤ E.sc.T := hE.2.1
  have hm1 : 1 ≤ F.m := F.fld_1701
  have hmn : F.m ≤ E.sc.n := F.m_le_n
  have hq₁ : aux_sym_10207.aux_sym_7570 E.w E.sc F.m F.q₁ := hc₁ E (hE.mono (by omega)) F
  have h_step_55190 : aux_sym_2804 (auxDef_1587 F X₀) ≤ 2 * E.Z ^ κ * E.sc.T := hc₂ E (hE.mono (by omega)) F hM X₀ hU
  have h_step_36059 : AuxNs2909 X₀ := aux_sym_1069.aux_sym_9113 (E := X₀) (E' := fun ω k => F.aux_sym_2741 k ω) hU
  have hXs : AuxNs2909 (fun ω k => F.aux_sym_2741 k ω) := aux_sym_1069.aux_sym_10511 (E := X₀) (E' := fun ω k => F.aux_sym_2741 k ω) hU
  have h_step_23585 := (aux_sym_3104 (E := X₀) (E' := fun ω k => F.aux_sym_2741 k ω)).mp hU |>.2.2
  have h_step_6856 : ∀ k', AuxNs2909 (F.aux_sym_2741 k') := (aux_iff_lem_1763 (E := F.aux_sym_2741)).mp hXs |>.1
  have aux_sym_939 : ∀ a : aux_sym_4209 L, aux_sym_4209.aux_sym_7508 E.g F.m a → aux_sym_10207.AuxNs5212 E.w E.sc E.aux_sym_2847 E.B F.m a :=
    fun a h => ⟨hm1, hmn, E.g, E.aux_sym_7415, E.fld_2971, h⟩
  have h_step_45916 : 0 < E.g.β := E.g.fld_2271
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := by linarith [E.aux_sym_5516]
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z := Real.coe_toNNReal _ (by positivity)
  have h_step_37854 : (0 : ℝ) < (E.A : ℝ≥0) := by rw [hA]; positivity
  have h_step_2415 : F.aux_decl_54 = F.aux_sym_5344 + F.c := AuxNs6324.aux_sym_8268 F
  have h_step_10602 : aux_sym_4209.aux_sym_7508 E.g F.m F.aux_decl_54 := by
    refine AuxNs5495.MeasurableMeasureNs74.aux_lem_32151 E (fun τ j k' => ?_) (fun τ j k' => ?_) (fun τ j k' hk' => ?_)
    · simp only [AuxNs3964.algHomDef_114]
      split_ifs
      · exact Real.toNNReal_le_one.mpr ((div_le_one h_step_37854).mpr (F.fld_1136 k'))
      · exact zero_le
    · simp only [AuxNs3964.algHomDef_114]
      split_ifs with h1 h2
      · exact Real.toNNReal_le_toNNReal (div_le_div_of_nonneg_right (F.fld_670 (Nat.le_succ k')) h_step_37854.le)
      · exact absurd ⟨h1.1, h1.2.1, by omega⟩ h2
      · exact zero_le
      · exact le_refl _
    · simp only [AuxNs3964.algHomDef_114]
      have : ¬ k' < F.r := by have := F.r_le; omega
      simp [this]
  have h_step_6216 := aux_sym_939 _ (AuxNs6324.aux_lem_6557 F)
  have h_step_13241 := aux_sym_939 _ (AuxNs6324.aux_lem_12328 F)
  have hTs := aux_sym_939 _ (AuxNs6324.aux_lem_33306 F)
  have h_step_15173 : aux_sym_10207.AuxNs5212 E.w E.sc E.aux_sym_2847 E.B F.m (F.aux_sym_5344 + F.c) := h_step_2415 ▸ aux_sym_939 _ h_step_10602
  have hd : dist (E.ℛ.aux_sym_3555 F.aux_decl_54 F.q X₀) (E.ℛ.aux_sym_3555 F.aux_sym_5344 F.q X₀ ⊞₂ E.ℛ.aux_sym_3555 F.c F.q X₀) ≤ E.sc.e * E.sc.T ^ 2 := by
    rw [h_step_2415]
    exact aux_sym_10207.AuxNs205.dist_le_lem_327 E.ℛ (by omega) h_step_6216 h_step_13241 h_step_15173 F.adm h_step_36059
  have : E.w.W.IsDense := E.w.toExt.aux_lem_6289
  have hsN : AuxNs3846 (finsetDef_124 F) :=
    aux_sym_10207.AuxNs205.aux_lem_13750 hXs _ (fun k' => E.ℛ.aux_sym_3123 _ hTs hq₁ (h_step_6856 k')) (fun k' => E.ℛ.fix _ hTs hq₁ (h_step_6856 k'))
  have hsF : aux_sym_34 (fun ω k' => F.aux_sym_2741 k' ω) (finsetDef_124 F) :=
    aux_sym_10207.AuxNs205.aux_lem_6628 hXs _ (fun k' => E.ℛ.aux_sym_3123 _ hTs hq₁ (h_step_6856 k')) (fun k' => E.ℛ.fix _ hTs hq₁ (h_step_6856 k'))
  have haF : aux_sym_34 X₀ (E.ℛ.aux_sym_3555 F.aux_sym_5344 F.q X₀) := E.ℛ.fix X₀ h_step_6216 F.adm h_step_36059
  have hcF : aux_sym_34 X₀ (E.ℛ.aux_sym_3555 F.c F.q X₀) := E.ℛ.fix X₀ h_step_13241 F.adm h_step_36059
  have aux_sym_8919 := (dist_eq_lem_62 h_step_23585.symm hsN hsF haF hcF).2
  have aux_sym_2202 : auxDef_3906 F X₀ = finsetDef_124 F ⊞₂ (E.ℛ.aux_sym_3555 F.aux_sym_5344 F.q X₀ ⊞₂ E.ℛ.aux_sym_3555 F.c F.q X₀) := by
    unfold auxDef_3906
    rw [aux_sym_10020.aux_sym_7494 (E.ℛ.aux_sym_3555 F.aux_sym_5344 F.q X₀) (finsetDef_124 F), aux_sym_8919]
  have hP : dist (E.ℛ.aux_sym_3555 F.aux_decl_54 F.q X₀ ⊞₂ finsetDef_124 F) (auxDef_3906 F X₀) ≤ E.sc.e * E.sc.T ^ 2 := by
    rw [aux_sym_2202, aux_sym_10020.aux_sym_7494 (E.ℛ.aux_sym_3555 F.aux_decl_54 F.q X₀) (finsetDef_124 F)]
    calc _ ≤ dist (finsetDef_124 F) (finsetDef_124 F) + dist (E.ℛ.aux_sym_3555 F.aux_decl_54 F.q X₀) (E.ℛ.aux_sym_3555 F.aux_sym_5344 F.q X₀ ⊞₂ E.ℛ.aux_sym_3555 F.c F.q X₀) :=
          aux_sym_10020.dist_lem_19 _ _ _ _
      _ ≤ _ := by rw [dist_self, zero_add]; exact hd
  have h_step_42243 : aux_sym_4249.aux_sym_127 (E.w.toAuxStruct6.W.M.Sub Unit) = 1 := by rw [aux_sym_3844.aux_sym_10508]; exact E.w.toAuxStruct6.W.mass
  set u₁ := E.ℛ.aux_sym_3555 F.aux_decl_54 F.q X₀ ⊞₂ finsetDef_124 F with hu₁
  set aux_sym_2424 := auxDef_3906 F X₀ with hu₂
  have hv₁ : E.S.aux_sym_195.aux_sym_10069 (E.S.aux_sym_195.aux_sym_344 (E.A • u₁)) = 0 := (E.S.aux_sym_195.dist_nnreal_eq_zero_lem _ 0).2.1
  have hv₂ : E.S.aux_sym_195.aux_sym_10069 (E.S.aux_sym_195.aux_sym_344 (E.A • aux_sym_2424)) = 0 := (E.S.aux_sym_195.dist_nnreal_eq_zero_lem _ 0).2.1
  have hn : dist (E.S.aux_sym_195.aux_sym_344 (E.A • u₁)) (E.S.aux_sym_195.aux_sym_344 (E.A • aux_sym_2424)) ≤
      (E.A : ℝ) * (E.sc.e * E.sc.T ^ 2) := by
    calc dist (E.S.aux_sym_195.aux_sym_344 (E.A • u₁)) (E.S.aux_sym_195.aux_sym_344 (E.A • aux_sym_2424)) ≤ dist (E.A • u₁).aux_sym_2728 (E.A • aux_sym_2424).aux_sym_2728 :=
          (E.S.aux_sym_195.dist_nnreal_eq_zero_lem _ _).1
      _ ≤ dist (E.A • u₁) (E.A • aux_sym_2424) := aux_sym_4249.aux_sym_6440.dist_le_lem_184 h_step_42243 _ _
      _ = (E.A : ℝ) * dist u₁ aux_sym_2424 := aux_sym_10020.dist_eq_of_nnreal_lem _ _ _
      _ ≤ _ := mul_le_mul_of_nonneg_left hP (NNReal.coe_nonneg _)
  have hb := aux_sym_9833.AuxNs1641.dist_le_lem_220 E.S.aux_sym_195 (auxDef_1587 F X₀) hv₁ hv₂
  have h_step_46732 : aux_sym_2804 (auxDef_1587 F X₀).aux_sym_2728 ≤ aux_sym_2804 (auxDef_1587 F X₀) := aux_sym_4249.aux_sym_6440.aux_le_lem_2853 h_step_42243 (auxDef_1587 F X₀)
  have hT : (100 : ℝ) ≤ E.sc.T := E.sc.aux_sym_5686
  have hZT : E.Z ≤ E.sc.T := (le_self_pow₀ aux_sym_1266 (by omega : c₁ + c₂ + κ + k + 8 ≠ 0)).trans hZc
  have he : E.sc.e ≤ (E.sc.T ^ E.aux_sym_2847)⁻¹ := E.aux_sym_7415.1.1.1
  have he0 : 0 ≤ E.sc.e := E.sc.aux_sym_1729.le
  have h_step_45489 : 0 < E.Z ^ k := by positivity
  have h2 : 2 * E.sc.T ^ (κ + 1 + k) * E.sc.T ^ 3 ≤ E.sc.T ^ E.aux_sym_2847 := by
    calc 2 * E.sc.T ^ (κ + 1 + k) * E.sc.T ^ 3 ≤ E.sc.T * E.sc.T ^ (κ + 1 + k) * E.sc.T ^ 3 := by
          gcongr; linarith
      _ = E.sc.T ^ (κ + k + 5) := by ring
      _ ≤ E.sc.T ^ E.aux_sym_2847 := pow_le_pow_right₀ (by linarith) (by omega)
  have h3 : E.sc.e * E.sc.T ^ E.aux_sym_2847 ≤ 1 := by
    rw [← le_div_iff₀ (by positivity), one_div]; exact he
  have h_step_7688 : 2 * E.Z ^ κ * E.sc.T * (E.Z * (E.sc.e * E.sc.T ^ 2)) ≤ (E.Z ^ k)⁻¹ := by
    rw [inv_eq_one_div, le_div_iff₀ h_step_45489]
    have h1 : E.Z ^ (κ + 1 + k) ≤ E.sc.T ^ (κ + 1 + k) := pow_le_pow_left₀ (by linarith) hZT _
    calc 2 * E.Z ^ κ * E.sc.T * (E.Z * (E.sc.e * E.sc.T ^ 2)) * E.Z ^ k
        = 2 * E.Z ^ (κ + 1 + k) * E.sc.T ^ 3 * E.sc.e := by ring
      _ ≤ 2 * E.sc.T ^ (κ + 1 + k) * E.sc.T ^ 3 * E.sc.e := by gcongr
      _ ≤ E.sc.T ^ E.aux_sym_2847 * E.sc.e := mul_le_mul_of_nonneg_right h2 he0
      _ ≤ 1 := by linarith [h3]
  have hfin : aux_sym_2804 (auxDef_1587 F X₀).aux_sym_2728 * dist (E.S.aux_sym_195.aux_sym_344 (E.A • u₁)) (E.S.aux_sym_195.aux_sym_344 (E.A • aux_sym_2424)) ≤
      E.g.β * (E.Z ^ k)⁻¹ := by
    calc aux_sym_2804 (auxDef_1587 F X₀).aux_sym_2728 * dist (E.S.aux_sym_195.aux_sym_344 (E.A • u₁)) (E.S.aux_sym_195.aux_sym_344 (E.A • aux_sym_2424))
        ≤ (2 * E.Z ^ κ * E.sc.T) * ((E.A : ℝ) * (E.sc.e * E.sc.T ^ 2)) :=
          mul_le_mul (h_step_46732.trans h_step_55190) hn dist_nonneg (by positivity)
      _ = E.g.β * (2 * E.Z ^ κ * E.sc.T * (E.Z * (E.sc.e * E.sc.T ^ 2))) := by rw [hA]; ring
      _ ≤ E.g.β * (E.Z ^ k)⁻¹ := mul_le_mul_of_nonneg_left h_step_7688 h_step_45916.le
  have hb' := (abs_le.mp hb).2
  show E.S.aux_sym_195.b (auxDef_1587 F X₀) (E.S.aux_sym_195.aux_sym_344 (E.A • u₁)) - E.g.β * (E.Z ^ k)⁻¹ ≤
    E.S.aux_sym_195.b (auxDef_1587 F X₀) (E.S.aux_sym_195.aux_sym_344 (E.A • aux_sym_2424))
  linarith

end aux_sym_10207.AuxNs3964.AuxNs3204

end
