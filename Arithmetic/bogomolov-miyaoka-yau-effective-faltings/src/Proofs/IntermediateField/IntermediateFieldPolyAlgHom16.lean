import Proofs.Valuation.ValuationAlgHomSubringEq2

noncomputable section

namespace aux_sym_5167.AuxNs6291.AuxNs6813

open Module Polynomial IntermediateField
open scoped NNReal Classical

theorem aux_lem_15897 : auxDef_10510 := by
  intro hC aux_sym_7773 hCe h_step_455 hNO h_step_52494 h_step_53365 h_step_40241
  intro L Ω F _ _ _ _ _ _ b S V hb hV f hN
  have hf := hN.full
  have hCK : V.ValuationPolyAlgHomStruct b f := aux_sym_7773 L Ω F b S V hb hV f hf
  obtain ⟨l, hN'⟩ := h_step_53365 L Ω F b S V hb hV f hN
  obtain ⟨hf', h_step_865, -⟩ := h_step_455 L Ω F b S V hb hV f l hf
  obtain ⟨u, hu⟩ : ∃ u : Ω, u = algebraMap L Ω l := ⟨_, rfl⟩
  have hcst : aux_sym_2745 Ω l = algebraMap Ω F u := by rw [hu]
  set g : F := (f - aux_sym_2745 Ω l)⁻¹ with hg
  have h_step_18108 : V.ValuationPolyAlgHomStruct b g := aux_sym_7773 L Ω F b S V hb hV g hf'
  have hbu : b u ≤ 1 := by
    rw [hu]
    exact hb.aux_le_lem_15 l
  have aux_sym_706 : f ≠ 0 := fun h => hCK.aux_sym_1074 0 (by simp [h])
  have h_step_20893 : f - algebraMap Ω F u ≠ 0 := fun h => hCK.aux_sym_1074 u (sub_eq_zero.1 h)
  have h_step_36097 : g * (f - algebraMap Ω F u) = 1 := by rw [hg, hcst, inv_mul_cancel₀ h_step_20893]
  have h_step_43013 : ∀ β, β ∉ S.aux_decl_114 → S.aux_sym_2786 β = β := by
    intro β hβ
    by_contra h
    apply hβ
    unfold AuxNs5357.aux_decl_114
    rw [Set.Finite.mem_toFinset]
    exact h
  have h_step_3722 : ∀ {h : F}, V.AuxNs6813 b h → ∀ β, V.aux_sym_8954 h β → V.AuxNs6868 Ω h β (S.aux_sym_2786 β) := by
    intro h h_step_45501 β hr
    by_cases hβ : β ∈ S.aux_decl_114
    · exact h_step_45501.glue β hβ
    · rw [h_step_43013 β hβ]
      exact aux_lem_29850 V hr
  have hr1 : ∀ x : aux_sym_9762 Ω F, x.aux_decl_218 0 f → b (x.val f) ≤ 1 → x.aux_decl_218 0 g → 1 ≤ b (x.val g) := by
    intro x hx1 hx2 hx3
    have hfr : x.aux_decl_218 0 (f - algebraMap Ω F u) :=
      x.aux_sym_3675 hC.aux_sym_7194 hC.aux_sym_3120 hx1 (x.aux_sym_1816 hC.fld_124 u)
    have hv1 : x.val (f - algebraMap Ω F u) = x.val f - u := by
      apply x.aux_lem_611 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926
      have e : f - algebraMap Ω F u - algebraMap Ω F (x.val f - u) = f - algebraMap Ω F (x.val f) := by
        rw [map_sub]
        ring
      rw [e]
      exact x.aux_sym_1310 hC.aux_sym_7926 hx1
    have aux_sym_3543 : x.val g * (x.val f - u) = 1 := by
      rw [← hv1, ← x.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 hx3 hfr, h_step_36097,
        ← map_one (algebraMap Ω F), x.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926]
    have h_step_38136 : b (x.val g) * b (x.val f - u) = 1 := by rw [← map_mul, aux_sym_3543, map_one]
    have h_step_4784 : b (x.val f - u) ≤ 1 := b.map_sub_le hx2 hbu
    by_contra h
    rw [not_le] at h
    have h5 : b (x.val g) * b (x.val f - u) < 1 :=
      lt_of_le_of_lt (mul_le_mul_of_nonneg_left h_step_4784 (by positivity)) (by rwa [mul_one])
    rw [h_step_38136] at h5
    exact lt_irrefl _ h5
  have aux_sym_4352 : ∀ x : aux_sym_9762 Ω F, ¬(x.aux_decl_218 0 f ∧ b (x.val f) ≤ 1) → x.aux_decl_218 0 g ∧ b (x.val g) < 1 := by
    intro x hx
    by_cases hx1 : x.aux_decl_218 0 f
    · have hx2 : 1 < b (x.val f) := not_le.1 (fun h => hx ⟨hx1, h⟩)
      have hvu : b (x.val f - u) = b (x.val f) := b.map_sub_eq_of_lt_left (lt_of_le_of_lt hbu hx2)
      have hv1 : x.val (f - algebraMap Ω F u) = x.val f - u := by
        apply x.aux_lem_611 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926
        have e : f - algebraMap Ω F u - algebraMap Ω F (x.val f - u) = f - algebraMap Ω F (x.val f) := by
          rw [map_sub]
          ring
        rw [e]
        exact x.aux_sym_1310 hC.aux_sym_7926 hx1
      have h_step_24427 : x.val f - u ≠ 0 := by
        intro h
        rw [h, map_zero] at hvu
        rw [← hvu] at hx2
        exact absurd hx2 (not_lt.2 zero_le_one)
      have hfr : x.aux_decl_218 0 (f - algebraMap Ω F u) :=
        x.aux_sym_3675 hC.aux_sym_7194 hC.aux_sym_3120 hx1 (x.aux_sym_1816 hC.fld_124 u)
      have h_step_26621 : x.aux_sym_61 (f - algebraMap Ω F u) = 0 := by
        rcases hfr with h | h
        · exact absurd h h_step_20893
        · by_contra aux_sym_8036
          have h1 : x.aux_decl_218 1 (f - algebraMap Ω F u - algebraMap Ω F 0) := by
            rw [map_zero, sub_zero]
            right
            omega
          exact h_step_24427 (hv1 ▸ x.aux_lem_611 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 h1)
      have hgr : x.aux_decl_218 0 g := by
        right
        rw [hg, hcst, x.aux_eq_lem_15486 hC.aux_sym_7194 h_step_20893, h_step_26621]
        omega
      refine ⟨hgr, ?_⟩
      have aux_sym_3543 : x.val g * (x.val f - u) = 1 := by
        rw [← hv1, ← x.aux_lem_585 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926 hgr hfr, h_step_36097,
          ← map_one (algebraMap Ω F), x.alg_hom_eq_lem_71 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926]
      have h_step_38136 : b (x.val g) * b (x.val f) = 1 := by rw [← hvu, ← map_mul, aux_sym_3543, map_one]
      by_contra h
      rw [not_lt] at h
      have h5 : b (x.val f) ≤ b (x.val g) * b (x.val f) := le_mul_of_one_le_left (by positivity) h
      rw [h_step_38136] at h5
      exact absurd hx2 (not_lt.2 h5)
    · have h_step_7377 := not_or.1 hx1
      have hneg : x.aux_sym_61 f < 0 := by
        have h := h_step_7377.2
        omega
      have h_step_26621 : x.aux_sym_61 (f - algebraMap Ω F u) = x.aux_sym_61 f := by
        have h1 : x.aux_decl_218 (x.aux_sym_61 f) (f - algebraMap Ω F u) :=
          x.aux_sym_3675 hC.aux_sym_7194 hC.aux_sym_3120 (Or.inr le_rfl) (x.aux_lem_27824 hneg.le (x.aux_sym_1816 hC.fld_124 u))
        rcases h1 with h | h
        · exact absurd h h_step_20893
        · refine le_antisymm ?_ h
          by_contra hlt
          rw [not_le] at hlt
          have h2 : x.aux_decl_218 (x.aux_sym_61 f + 1) ((f - algebraMap Ω F u) + algebraMap Ω F u) :=
            hC.aux_sym_3120 Ω F x _ _ _ (Or.inr (by omega)) (x.aux_lem_27824 (by omega) (x.aux_sym_1816 hC.fld_124 u))
          rw [sub_add_cancel] at h2
          rcases h2 with h2 | h2
          · exact aux_sym_706 h2
          · omega
      have hgp : 1 ≤ x.aux_sym_61 g := by
        rw [hg, hcst, x.aux_eq_lem_15486 hC.aux_sym_7194 h_step_20893, h_step_26621]
        omega
      refine ⟨Or.inr (by omega), ?_⟩
      have aux_sym_6589 : x.val g = 0 := x.aux_lem_611 hC.aux_sym_7194 hC.aux_sym_3120 hC.fld_124 hC.aux_sym_7926
        (by rw [map_zero, sub_zero]; exact Or.inr hgp)
      rw [aux_sym_6589, map_zero]
      exact zero_lt_one
  haveI : Nonempty S.aux_sym_10325 := by
    obtain ⟨i⟩ := S.pos
    haveI := hC.fld_2430 L (S.K i)
    obtain ⟨P⟩ := (inferInstance : Nonempty (aux_sym_9762 L (S.K i)))
    exact ⟨⟨i, P⟩⟩
  obtain ⟨sp, h_step_46670⟩ : ∃ sp : aux_sym_9762 Ω F → S.aux_sym_10325, ∀ x, sp x = if x.aux_decl_218 0 f ∧ b (x.val f) ≤ 1 then
      Classical.epsilon (fun β => V.aux_sym_995 b f β x) else Classical.epsilon (fun β => V.aux_sym_995 b g β x) :=
    ⟨_, fun _ => rfl⟩
  have h_step_11018 := hCe L Ω F b S V hb hV f hf
  have h_step_21566 := hCe L Ω F b S V hb hV g hf'
  have h_step_14864 : ∀ x, x.aux_decl_218 0 f → b (x.val f) ≤ 1 → V.aux_sym_995 b f (sp x) x := by
    intro x h1 h2
    rw [h_step_46670, if_pos ⟨h1, h2⟩]
    exact Classical.epsilon_spec (h_step_11018.1 x h1 h2)
  have h_step_10906 : ∀ x, ¬(x.aux_decl_218 0 f ∧ b (x.val f) ≤ 1) → V.aux_sym_995 b g (sp x) x := by
    intro x h
    rw [h_step_46670, if_neg h]
    obtain ⟨h1, h2⟩ := aux_sym_4352 x h
    exact Classical.epsilon_spec (h_step_21566.1 x h1 h2.le)
  have h_step_12049 : ∀ γ x, ¬(x.aux_decl_218 0 f ∧ b (x.val f) ≤ 1) → V.aux_sym_995 b g γ x → V.ev γ g = 0 := by
    intro γ x hx hc
    have h1 := hc.2.2 g h_step_18108.self
    have h2 : b (x.val g - algebraMap L Ω 0) < 1 := by
      rw [map_zero, sub_zero]
      exact (aux_sym_4352 x hx).2
    exact hb.aux_eq_lem_8815 h1 h2
  obtain ⟨-, -, h_step_38086⟩ := hNO L Ω F b S V hb hV f hN
  obtain ⟨-, -, h_step_9886⟩ := hNO L Ω F b S V hb hV g hN'
  have hA1 : ∀ β, V.aux_sym_8954 f β → ∀ x, (sp x = β ∨ sp x = S.aux_sym_2786 β) ↔ V.aux_sym_995 b f β x := by
    intro β hr x
    constructor
    · intro hs
      by_cases hx : x.aux_decl_218 0 f ∧ b (x.val f) ≤ 1
      · have hc := h_step_14864 x hx.1 hx.2
        rcases hs with h | h
        · rw [h] at hc
          exact hc
        · rw [h] at hc
          exact (hCK.aux_sym_9434 _ _ x hc).2 (aux_lem_13780 (h_step_3722 hN β hr))
      · exfalso
        have hc := h_step_10906 x hx
        have h_step_47391 : V.aux_sym_8954 f (sp x) := by
          rcases hs with h | h
          · rw [h]
            exact hr
          · rw [h]
            exact (h_step_3722 hN β hr).2.1
        exact ((h_step_865 (sp x)).2.2 ⟨hc.1, h_step_12049 _ x hx hc⟩) h_step_47391
    · intro hc
      have hx1 : x.aux_decl_218 0 f := hc.2.1
      have hx2 : b (x.val f) ≤ 1 := hb.aux_le_lem_1249 (hc.2.2 f hCK.self)
      exact (h_step_38086 β (sp x) hr).1 ((hCK.aux_sym_9434 β (sp x) x hc).1 (h_step_14864 x hx1 hx2))
  have hA2 : ∀ β, ¬V.aux_sym_8954 f β → ∀ x, (sp x = β ∨ sp x = S.aux_sym_2786 β) ↔ V.aux_sym_995 b g β x := by
    intro β hr x
    have hr' : V.aux_sym_8954 g β := ((h_step_865 β).2.1 hr).1
    have aux_sym_398 : V.ev β g = 0 := ((h_step_865 β).2.1 hr).2
    constructor
    · intro hs
      by_cases hx : x.aux_decl_218 0 f ∧ b (x.val f) ≤ 1
      · exfalso
        have hc := h_step_14864 x hx.1 hx.2
        rcases hs with h | h
        · rw [h] at hc
          exact hr hc.1
        · rw [h] at hc
          have h2 := (h_step_3722 hN _ hc.1).2.1
          rw [S.aux_sym_5386] at h2
          exact hr h2
      · have hc := h_step_10906 x hx
        rcases hs with h | h
        · rw [h] at hc
          exact hc
        · rw [h] at hc
          exact (h_step_18108.aux_sym_9434 _ _ x hc).2 (aux_lem_13780 (h_step_3722 hN' β hr'))
    · intro hc
      have hx : ¬(x.aux_decl_218 0 f ∧ b (x.val f) ≤ 1) := by
        rintro ⟨h1, h2⟩
        have h3 := hr1 x h1 h2 hc.2.1
        have h4 := hc.2.2 g h_step_18108.self
        rw [aux_sym_398, map_zero, sub_zero] at h4
        exact absurd h3 (not_le.2 h4)
      exact (h_step_9886 β (sp x) hr').1 ((h_step_18108.aux_sym_9434 β (sp x) x hc).1 (h_step_10906 x hx))
  have aux_sym_4735 : ∀ β, V.aux_sym_8954 f β → (fun x => sp x = β ∨ sp x = S.aux_sym_2786 β) = V.aux_sym_995 b f β :=
    fun β hr => funext fun x => propext (hA1 β hr x)
  have aux_sym_2947 : ∀ β, ¬V.aux_sym_8954 f β → (fun x => sp x = β ∨ sp x = S.aux_sym_2786 β) = V.aux_sym_995 b g β :=
    fun β hr => funext fun x => propext (hA2 β hr x)
  refine ⟨sp, fun β => ?_, fun β hβ x => hA1 β (hN.glue β hβ).1 x, fun w hw => ?_⟩
  · by_cases hr : V.aux_sym_8954 f β
    · rw [aux_sym_4735 β hr]
      exact h_step_52494 L Ω F b S V hb hV f β hN hr
    · rw [aux_sym_2947 β hr]
      exact h_step_52494 L Ω F b S V hb hV g β hN' ((h_step_865 β).2.1 hr).1
  · by_cases hwf : w f ≤ 1
    · obtain ⟨β, hr, -, hloc⟩ := h_step_40241 L Ω F b S V hb hV f w hN hw hwf
      exact ⟨β, by rw [aux_sym_4735 β hr]; exact hloc⟩
    · have hwu : w (algebraMap Ω F u) ≤ 1 := by
        rw [hw]
        exact hbu
      have h_step_50444 : 1 < w f := not_le.1 hwf
      have h_step_17737 : w g < 1 := by
        rw [hg, hcst, map_inv₀, w.map_sub_eq_of_lt_left (lt_of_le_of_lt hwu h_step_50444)]
        exact inv_lt_one_of_one_lt₀ h_step_50444
      obtain ⟨β, hr, aux_sym_398, hloc⟩ := h_step_40241 L Ω F b S V hb hV g w hN' hw h_step_17737.le
      have hnr : ¬V.aux_sym_8954 f β := (h_step_865 β).2.2 ⟨hr, aux_sym_398 h_step_17737⟩
      exact ⟨β, by rw [aux_sym_2947 β hnr]; exact hloc⟩

end aux_sym_5167.AuxNs6291.AuxNs6813
