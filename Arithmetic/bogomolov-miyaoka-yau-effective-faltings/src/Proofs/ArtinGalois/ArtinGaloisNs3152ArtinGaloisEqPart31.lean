import Proofs.CoreArithmetic.ArtinGaloisNs3152CountSumMem402

noncomputable section

namespace Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem artin_galois_eq_lem_4914 : IsMonoNeZeroPred := by
  intro hC val_fld_4704 hCe h_step_hyp_568 hNO h_eq_hyp_9156 h_finite_hyp_214 h_step_hyp_45588
  intro L Ω F _ _ _ _ _ _ b S V hb hV f hN
  have hf := hN.full
  have hCK : V.CoreArithmeticStruct294 b f := val_fld_4704 L Ω F b S V hb hV f hf
  obtain ⟨l, hN'⟩ := h_finite_hyp_214 L Ω F b S V hb hV f hN
  obtain ⟨hf', h_step_hyp_1040, -⟩ := h_step_hyp_568 L Ω F b S V hb hV f l hf
  obtain ⟨u, hu⟩ : ∃ u : Ω, u = algebraMap L Ω l := ⟨_, rfl⟩
  have hcst : IsAbelianHeightsLePred24 Ω l = algebraMap Ω F u := by rw [hu]
  set g : F := (f - IsAbelianHeightsLePred24 Ω l)⁻¹ with hg
  have h_eq_hyp_3172 : V.CoreArithmeticStruct294 b g := val_fld_4704 L Ω F b S V hb hV g hf'
  have hbu : b u ≤ 1 := by
    rw [hu]
    exact hb.abelian_heights_le_lem_6 l
  have core_arithmetic_eq_zero_lem_46 : f ≠ 0 := fun h => hCK.matrix_linear_ne_lem_12 0 (by simp [h])
  have h_ne_zero_hyp_718 : f - algebraMap Ω F u ≠ 0 := fun h => hCK.matrix_linear_ne_lem_12 u (sub_eq_zero.1 h)
  have h_step_hyp_40866 : g * (f - algebraMap Ω F u) = 1 := by rw [hg, hcst, inv_mul_cancel₀ h_ne_zero_hyp_718]
  have h_step_hyp_48606 : ∀ β, β ∉ S.convexMeasureDef_14 → S.matrix_linear_eq_lem_3368 β = β := by
    intro β hβ
    by_contra h
    apply hβ
    unfold MatrixLinearNs2202.convexMeasureDef_14
    rw [Set.Finite.mem_toFinset]
    exact h
  have h_step_hyp_4224 : ∀ {h : F}, V.ArtinGaloisNs3152 b h → ∀ β, V.MatrixLinearNs2330 h β → V.CoreArithmeticNs3992 Ω h β (S.matrix_linear_eq_lem_3368 β) := by
    intro h h_eq_hyp_7904 β hr
    by_cases hβ : β ∈ S.convexMeasureDef_14
    · exact h_eq_hyp_7904.glue β hβ
    · rw [h_step_hyp_48606 β hβ]
      exact core_arithmetic_eq_lem_23088 V hr
  have hr1 : ∀ x : Place Ω F, x.suppSumProdDef 0 f → b (x.val f) ≤ 1 → x.suppSumProdDef 0 g → 1 ≤ b (x.val g) := by
    intro x hx1 hx2 hx3
    have hfr : x.suppSumProdDef 0 (f - algebraMap Ω F u) :=
      x.matrix_linear_eq_lem_4472 hC.val_eq_lem_308 hC.artinGaloisDef_482 hx1 (x.artin_galois_eq_lem_1500 hC.val_fld_270 u)
    have hv1 : x.val (f - algebraMap Ω F u) = x.val f - u := by
      apply x.matrix_linear_eq_lem_226 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816
      have e : f - algebraMap Ω F u - algebraMap Ω F (x.val f - u) = f - algebraMap Ω F (x.val f) := by
        rw [map_sub]
        ring
      rw [e]
      exact x.matrix_linear_prop_lem_254 hC.val_fld_4816 hx1
    have matrix_linear_eq_lem_4296 : x.val g * (x.val f - u) = 1 := by
      rw [← hv1, ← x.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 hx3 hfr, h_step_hyp_40866,
        ← map_one (algebraMap Ω F), x.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816]
    have h_log_le_hyp_782 : b (x.val g) * b (x.val f - u) = 1 := by rw [← map_mul, matrix_linear_eq_lem_4296, map_one]
    have h_val_hyp_28 : b (x.val f - u) ≤ 1 := b.map_sub_le hx2 hbu
    by_contra h
    rw [not_le] at h
    have h5 : b (x.val g) * b (x.val f - u) < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left h_val_hyp_28 (by positivity)) (by rwa [mul_one])
    rw [h_log_le_hyp_782] at h5
    exact lt_irrefl _ h5
  have norm_le_lem_480 : ∀ x : Place Ω F, ¬(x.suppSumProdDef 0 f ∧ b (x.val f) ≤ 1) → x.suppSumProdDef 0 g ∧ b (x.val g) < 1 := by
    intro x hx
    by_cases hx1 : x.suppSumProdDef 0 f
    · have hx2 : 1 < b (x.val f) := not_le.1 (fun h => hx ⟨hx1, h⟩)
      have hvu : b (x.val f - u) = b (x.val f) := b.map_sub_eq_of_lt_left (lt_of_le_of_lt hbu hx2)
      have hv1 : x.val (f - algebraMap Ω F u) = x.val f - u := by
        apply x.matrix_linear_eq_lem_226 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816
        have e : f - algebraMap Ω F u - algebraMap Ω F (x.val f - u) = f - algebraMap Ω F (x.val f) := by
          rw [map_sub]
          ring
        rw [e]
        exact x.matrix_linear_prop_lem_254 hC.val_fld_4816 hx1
      have h_ne_zero_hyp_870 : x.val f - u ≠ 0 := by
        intro h
        rw [h, map_zero] at hvu
        rw [← hvu] at hx2
        exact absurd hx2 (not_lt.2 zero_le_one)
      have hfr : x.suppSumProdDef 0 (f - algebraMap Ω F u) :=
        x.matrix_linear_eq_lem_4472 hC.val_eq_lem_308 hC.artinGaloisDef_482 hx1 (x.artin_galois_eq_lem_1500 hC.val_fld_270 u)
      have h_step_hyp_30152 : x.nat_deg_exists_lem (f - algebraMap Ω F u) = 0 := by
        rcases hfr with h | h
        · exact absurd h h_ne_zero_hyp_718
        · by_contra coeff_ne_zero_of_val_lem
          have h1 : x.suppSumProdDef 1 (f - algebraMap Ω F u - algebraMap Ω F 0) := by
            rw [map_zero, sub_zero]
            right
            omega
          exact h_ne_zero_hyp_870 (hv1 ▸ x.matrix_linear_eq_lem_226 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 h1)
      have hgr : x.suppSumProdDef 0 g := by
        right
        rw [hg, hcst, x.artin_galois_eq_lem_9850 hC.val_eq_lem_308 h_ne_zero_hyp_718, h_step_hyp_30152]
        omega
      refine ⟨hgr, ?_⟩
      have matrix_linear_eq_lem_4296 : x.val g * (x.val f - u) = 1 := by
        rw [← hv1, ← x.artin_galois_mem_lem_24 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816 hgr hfr, h_step_hyp_40866,
          ← map_one (algebraMap Ω F), x.val_iff_lem_102 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816]
      have h_log_le_hyp_782 : b (x.val g) * b (x.val f) = 1 := by rw [← hvu, ← map_mul, matrix_linear_eq_lem_4296, map_one]
      by_contra h
      rw [not_lt] at h
      have h5 : b (x.val f) ≤ b (x.val g) * b (x.val f) := le_mul_of_one_le_left (by positivity) h
      rw [h_log_le_hyp_782] at h5
      exact absurd hx2 (not_lt.2 h5)
    · have h_step_hyp_8388 := not_or.1 hx1
      have hneg : x.nat_deg_exists_lem f < 0 := by
        have h := h_step_hyp_8388.2
        omega
      have h_step_hyp_30152 : x.nat_deg_exists_lem (f - algebraMap Ω F u) = x.nat_deg_exists_lem f := by
        have h1 : x.suppSumProdDef (x.nat_deg_exists_lem f) (f - algebraMap Ω F u) :=
          x.matrix_linear_eq_lem_4472 hC.val_eq_lem_308 hC.artinGaloisDef_482 (Or.inr le_rfl) (x.sum_mem_lem_1812 hneg.le (x.artin_galois_eq_lem_1500 hC.val_fld_270 u))
        rcases h1 with h | h
        · exact absurd h h_ne_zero_hyp_718
        · refine le_antisymm ?_ h
          by_contra hlt
          rw [not_le] at hlt
          have h2 : x.suppSumProdDef (x.nat_deg_exists_lem f + 1) ((f - algebraMap Ω F u) + algebraMap Ω F u) :=
            hC.artinGaloisDef_482 Ω F x _ _ _ (Or.inr (by omega)) (x.sum_mem_lem_1812 (by omega) (x.artin_galois_eq_lem_1500 hC.val_fld_270 u))
          rw [sub_add_cancel] at h2
          rcases h2 with h2 | h2
          · exact core_arithmetic_eq_zero_lem_46 h2
          · omega
      have hgp : 1 ≤ x.nat_deg_exists_lem g := by
        rw [hg, hcst, x.artin_galois_eq_lem_9850 hC.val_eq_lem_308 h_ne_zero_hyp_718, h_step_hyp_30152]
        omega
      refine ⟨Or.inr (by omega), ?_⟩
      have core_arithmetic_eq_lem_15176 : x.val g = 0 := x.matrix_linear_eq_lem_226 hC.val_eq_lem_308 hC.artinGaloisDef_482 hC.val_fld_270 hC.val_fld_4816
        (by rw [map_zero, sub_zero]; exact Or.inr hgp)
      rw [core_arithmetic_eq_lem_15176, map_zero]
      exact zero_lt_one
  haveI : Nonempty S.CoreArithmeticNs3758 := by
    obtain ⟨i⟩ := S.pos
    haveI := hC.val_fld_5518 L (S.K i)
    obtain ⟨P⟩ := (inferInstance : Nonempty (Place L (S.K i)))
    exact ⟨⟨i, P⟩⟩
  obtain ⟨sp, h_step_hyp_52716⟩ : ∃ sp : Place Ω F → S.CoreArithmeticNs3758, ∀ x, sp x = if x.suppSumProdDef 0 f ∧ b (x.val f) ≤ 1 then
      Classical.epsilon (fun β => V.ConvexMeasureGenNs b f β x) else Classical.epsilon (fun β => V.ConvexMeasureGenNs b g β x) :=
    ⟨_, fun _ => rfl⟩
  have h_step_hyp_12486 := hCe L Ω F b S V hb hV f hf
  have h_eq_hyp_3804 := hCe L Ω F b S V hb hV g hf'
  have h_step_hyp_16866 : ∀ x, x.suppSumProdDef 0 f → b (x.val f) ≤ 1 → V.ConvexMeasureGenNs b f (sp x) x := by
    intro x h1 h2
    rw [h_step_hyp_52716, if_pos ⟨h1, h2⟩]
    exact Classical.epsilon_spec (h_step_hyp_12486.1 x h1 h2)
  have h_scheme_hyp_12 : ∀ x, ¬(x.suppSumProdDef 0 f ∧ b (x.val f) ≤ 1) → V.ConvexMeasureGenNs b g (sp x) x := by
    intro x h
    rw [h_step_hyp_52716, if_neg h]
    obtain ⟨h1, h2⟩ := norm_le_lem_480 x h
    exact Classical.epsilon_spec (h_eq_hyp_3804.1 x h1 h2.le)
  have h_step_hyp_13654 : ∀ γ x, ¬(x.suppSumProdDef 0 f ∧ b (x.val f) ≤ 1) → V.ConvexMeasureGenNs b g γ x → V.ev γ g = 0 := by
    intro γ x hx hc
    have h1 := hc.2.2 g h_eq_hyp_3172.self
    have h2 : b (x.val g - algebraMap L Ω 0) < 1 := by
      rw [map_zero, sub_zero]
      exact (norm_le_lem_480 x hx).2
    exact hb.core_arithmetic_le_lem_3692 h1 h2
  obtain ⟨-, -, h_step_hyp_43132⟩ := hNO L Ω F b S V hb hV f hN
  obtain ⟨-, -, h_step_hyp_11252⟩ := hNO L Ω F b S V hb hV g hN'
  have hA1 : ∀ β, V.MatrixLinearNs2330 f β → ∀ x, (sp x = β ∨ sp x = S.matrix_linear_eq_lem_3368 β) ↔ V.ConvexMeasureGenNs b f β x := by
    intro β hr x
    constructor
    · intro hs
      by_cases hx : x.suppSumProdDef 0 f ∧ b (x.val f) ≤ 1
      · have hc := h_step_hyp_16866 x hx.1 hx.2
        rcases hs with h | h
        · rw [h] at hc
          exact hc
        · rw [h] at hc
          exact (hCK.linear_recurrence_iff_lem_94 _ _ x hc).2 (core_arithmetic_eq_lem_10634 (h_step_hyp_4224 hN β hr))
      · exfalso
        have hc := h_scheme_hyp_12 x hx
        have h_step_hyp_53530 : V.MatrixLinearNs2330 f (sp x) := by
          rcases hs with h | h
          · rw [h]
            exact hr
          · rw [h]
            exact (h_step_hyp_4224 hN β hr).2.1
        exact ((h_step_hyp_1040 (sp x)).2.2 ⟨hc.1, h_step_hyp_13654 _ x hx hc⟩) h_step_hyp_53530
    · intro hc
      have hx1 : x.suppSumProdDef 0 f := hc.2.1
      have hx2 : b (x.val f) ≤ 1 := hb.core_arithmetic_le_lem_884 (hc.2.2 f hCK.self)
      exact (h_step_hyp_43132 β (sp x) hr).1 ((hCK.linear_recurrence_iff_lem_94 β (sp x) x hc).1 (h_step_hyp_16866 x hx1 hx2))
  have hA2 : ∀ β, ¬V.MatrixLinearNs2330 f β → ∀ x, (sp x = β ∨ sp x = S.matrix_linear_eq_lem_3368 β) ↔ V.ConvexMeasureGenNs b g β x := by
    intro β hr x
    have hr' : V.MatrixLinearNs2330 g β := ((h_step_hyp_1040 β).2.1 hr).1
    have matrix_linear_eq_of_mvpoly_poly_lem_12 : V.ev β g = 0 := ((h_step_hyp_1040 β).2.1 hr).2
    constructor
    · intro hs
      by_cases hx : x.suppSumProdDef 0 f ∧ b (x.val f) ≤ 1
      · exfalso
        have hc := h_step_hyp_16866 x hx.1 hx.2
        rcases hs with h | h
        · rw [h] at hc
          exact hr hc.1
        · rw [h] at hc
          have h2 := (h_step_hyp_4224 hN _ hc.1).2.1
          rw [S.prop_fld_1118] at h2
          exact hr h2
      · have hc := h_scheme_hyp_12 x hx
        rcases hs with h | h
        · rw [h] at hc
          exact hc
        · rw [h] at hc
          exact (h_eq_hyp_3172.linear_recurrence_iff_lem_94 _ _ x hc).2 (core_arithmetic_eq_lem_10634 (h_step_hyp_4224 hN' β hr'))
    · intro hc
      have hx : ¬(x.suppSumProdDef 0 f ∧ b (x.val f) ≤ 1) := by
        rintro ⟨h1, h2⟩
        have h3 := hr1 x h1 h2 hc.2.1
        have h4 := hc.2.2 g h_eq_hyp_3172.self
        rw [matrix_linear_eq_of_mvpoly_poly_lem_12, map_zero, sub_zero] at h4
        exact absurd h3 (not_le.2 h4)
      exact (h_step_hyp_11252 β (sp x) hr').1 ((h_eq_hyp_3172.linear_recurrence_iff_lem_94 β (sp x) x hc).1 (h_scheme_hyp_12 x hx))
  have val_fld_2826 : ∀ β, V.MatrixLinearNs2330 f β → (fun x => sp x = β ∨ sp x = S.matrix_linear_eq_lem_3368 β) = V.ConvexMeasureGenNs b f β :=
    fun β hr => funext fun x => propext (hA1 β hr x)
  have val_fld_1674 : ∀ β, ¬V.MatrixLinearNs2330 f β → (fun x => sp x = β ∨ sp x = S.matrix_linear_eq_lem_3368 β) = V.ConvexMeasureGenNs b g β :=
    fun β hr => funext fun x => propext (hA2 β hr x)
  refine ⟨sp, fun β => ?_, fun β hβ x => hA1 β (hN.glue β hβ).1 x, fun w hw => ?_⟩
  · by_cases hr : V.MatrixLinearNs2330 f β
    · rw [val_fld_2826 β hr]
      exact h_eq_hyp_9156 L Ω F b S V hb hV f β hN hr
    · rw [val_fld_1674 β hr]
      exact h_eq_hyp_9156 L Ω F b S V hb hV g β hN' ((h_step_hyp_1040 β).2.1 hr).1
  · by_cases hwf : w f ≤ 1
    · obtain ⟨β, hr, -, hloc⟩ := h_step_hyp_45588 L Ω F b S V hb hV f w hN hw hwf
      exact ⟨β, by rw [val_fld_2826 β hr]; exact hloc⟩
    · have hwu : w (algebraMap Ω F u) ≤ 1 := by
        rw [hw]
        exact hbu
      have h_lt_hyp_2088 : 1 < w f := not_le.1 hwf
      have h_step_hyp_20044 : w g < 1 := by
        rw [hg, hcst, map_inv₀, w.map_sub_eq_of_lt_left (lt_of_le_of_lt hwu h_lt_hyp_2088)]
        exact inv_lt_one_of_one_lt₀ h_lt_hyp_2088
      obtain ⟨β, hr, matrix_linear_eq_of_mvpoly_poly_lem_12, hloc⟩ := h_step_hyp_45588 L Ω F b S V hb hV g w hN' hw h_step_hyp_20044.le
      have hnr : ¬V.MatrixLinearNs2330 f β := (h_step_hyp_1040 β).2.2 ⟨hr, matrix_linear_eq_of_mvpoly_poly_lem_12 h_step_hyp_20044⟩
      exact ⟨β, by rw [val_fld_1674 β hnr]; exact hloc⟩

end Arithmetic2.CoreArithmeticNs3662.ArtinGaloisNs3152
