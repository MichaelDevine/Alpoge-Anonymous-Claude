module

public import Proofs.Measure.MeasureGaloisNumberFieldEq17
public import Proofs.Measure.MeasurableMeasureIntegrableEq32
public import Proofs.Measure.MeasurableMeasureGalois3
public import Proofs.Measure.MeasurableMeasureGalois8
public import Proofs.Measure.MeasureGaloisNumberFieldLe172
public import Proofs.Measure.MeasureGaloisNumberField45

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2255.MeasureGaloisNs
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

section Defs

variable {E : AuxNs3964 L}

open Classical in
def auxDef_11789 (F : E.AuxNs6642) : AuxNs2220 L :=
  fun τ' j => if j < E.aux_sym_7328 ∧ E.auxDef_12773 (τ', j) = (τ', j) ∧ (τ', j) ≠ F.V then F.r else 0

def auxDef_11894 (F : E.AuxNs6642) : AuxNs2220 L := aux_sym_7240 F.τ F.i F.f + aux_sym_7240 F.V.1 F.V.2 F.r

end Defs

section Lemmas

variable {E : AuxNs3964 L}

theorem eq_of_alg_hom_lem_41 (x : (L ≃ₐ[ℚ] L) × ℕ) : E.auxDef_12773 (E.auxDef_12773 x) = E.auxDef_12773 x := by
  have hm : 0 < E.m₁ := E.fld_423
  have hq : (E.aux_sym_7328 - 1 - (E.auxDef_12773 x).2) / E.m₁ = 0 := by
    show (E.aux_sym_7328 - 1 - (x.2 + (E.aux_sym_7328 - 1 - x.2) / E.m₁ * E.m₁)) / E.m₁ = 0
    rw [← Nat.sub_sub]
    generalize E.aux_sym_7328 - 1 - x.2 = a
    apply Nat.div_eq_of_lt
    have h1 := Nat.div_add_mod a E.m₁
    have h2 := Nat.mod_lt a hm
    rw [mul_comm] at h1
    generalize a / E.m₁ * E.m₁ = t at h1 ⊢
    omega
  rw [show E.auxDef_12773 (E.auxDef_12773 x) = (E.aux_sym_2504⁻¹ ^ ((E.aux_sym_7328 - 1 - (E.auxDef_12773 x).2) / E.m₁) * (E.auxDef_12773 x).1,
    (E.auxDef_12773 x).2 + (E.aux_sym_7328 - 1 - (E.auxDef_12773 x).2) / E.m₁ * E.m₁) from rfl, hq]
  simp

theorem aux_lt_lem_672 (F : E.AuxNs6642) : F.i < F.V.2 := by
  have hm : 0 < E.m₁ := E.fld_423
  have hq : 0 < (E.aux_sym_7328 - 1 - F.i) / E.m₁ := Nat.div_pos (by have := F.aux_sym_5094; omega) hm
  show F.i < F.i + (E.aux_sym_7328 - 1 - F.i) / E.m₁ * E.m₁
  have h := Nat.mul_pos hq hm
  generalize (E.aux_sym_7328 - 1 - F.i) / E.m₁ * E.m₁ = t at h ⊢
  omega

theorem aux_lem_24067 (F : E.AuxNs6642) : aux_sym_4209.aux_sym_7508 E.g F.m F.c := by
  unfold AuxNs6642.c
  refine AuxNs5495.MeasurableMeasureNs74.aux_lem_32151 E (fun τ j k => ?_) (fun τ j k => ?_) (fun τ j k hk => ?_)
  · split_ifs
    · exact zero_le_one
    · exact AuxNs5495.MeasurableMeasureNs74.le_of_alg_hom_lem_36 E F.r (fun _ _ k => F.fld_1136 k) τ j k
  · split_ifs
    · exact le_rfl
    · exact AuxNs5495.MeasurableMeasureNs74.le_of_alg_hom_lem_27 E F.r (fun _ _ => F.fld_670) τ j k
  · split_ifs
    · rfl
    · exact AuxNs5495.MeasurableMeasureNs74.eq_zero_of_alg_hom_lem_14 E _ (F.r_le.trans hk) τ j

theorem le_of_alg_hom_lem_60 (F : E.AuxNs6642) (τ : L ≃ₐ[ℚ] L) (j : ℕ) : auxDef_11789 F τ j ≤ F.r := by
  unfold auxDef_11789
  split_ifs
  · exact le_rfl
  · exact Nat.zero_le _

theorem le_of_alg_hom_lem_69 (F : E.AuxNs6642) (τ : L ≃ₐ[ℚ] L) (j : ℕ) : auxDef_11894 F τ j ≤ F.r := by
  have hV := aux_lt_lem_672 F
  have hf := F.aux_sym_1246
  simp only [auxDef_11894, Pi.add_apply, aux_sym_7240]
  split_ifs with h1 h2 h2
  · exfalso
    have e1 := h1.2
    have e2 := h2.2
    omega
  · omega
  · omega
  · omega

theorem le_of_alg_hom_lem_85 (F : E.AuxNs6642) (τ : L ≃ₐ[ℚ] L) (k : ℕ) (μ : ℝ) :
    F.c τ k μ ≤ E.aux_sym_205 (auxDef_11789 F) τ k μ := by
  simp only [AuxNs6642.c, AuxNs3964.aux_sym_8338, AuxNs3964.aux_sym_205]
  refine Finset.sum_le_sum fun j hj => ?_
  by_cases hV : (τ, j) = F.V
  · rw [if_pos hV, zero_mul]
    split_ifs
    · exact zero_le
    · exact le_rfl
  · rw [if_neg hV]
    by_cases hc : j < E.aux_sym_7328 ∧ E.auxDef_12773 (τ, j) = (τ, j) ∧ k < F.r
    · have hg : auxDef_11789 F τ j = F.r := by
        unfold auxDef_11789
        rw [if_pos ⟨hc.1, hc.2.1, hV⟩]
      rw [if_pos (by rw [hg]; exact hc.2.2)]
      exact (mul_le_mul_of_nonneg_right
        (AuxNs5495.MeasurableMeasureNs74.le_of_alg_hom_lem_36 E F.r (fun _ _ k => F.fld_1136 k) τ j k)
        (zero_le)).trans_eq (one_mul _)
    · rw [AuxNs5495.MeasurableMeasureNs74.lt_of_alg_hom_lem_14, if_neg hc, zero_mul]
      exact zero_le

theorem aux_lem_30761 (F : E.AuxNs6642) : E.algHomDef_125 (auxDef_11894 F) (auxDef_11789 F) := by
  rintro ⟨a, b⟩ ⟨c, d⟩ _ _ hfx hgy
  have hy : E.auxDef_12773 (c, d) = (c, d) ∧ (c, d) ≠ F.V := by
    unfold auxDef_11789 at hgy
    split_ifs at hgy with h
    · exact ⟨h.2.1, h.2.2⟩
    · exact absurd rfl hgy
  have hx : E.auxDef_12773 (a, b) = F.V := by
    simp only [auxDef_11894, Pi.add_apply, aux_sym_7240] at hfx
    by_cases h1 : a = F.τ ∧ b = F.i
    · rw [h1.1, h1.2]
      rfl
    · rw [if_neg h1, zero_add] at hfx
      split_ifs at hfx with h2
      · have : (a, b) = F.V := Prod.ext h2.1 h2.2
        rw [this]
        exact eq_of_alg_hom_lem_41 (F.τ, F.i)
      · exact absurd rfl hfx
  rw [hx, hy.1]
  exact fun h => hy.2 h.symm

theorem le_of_alg_hom_lem_70 (E : AuxNs3964 L) (τ₀ : L ≃ₐ[ℚ] L) (i f : ℕ) : E.aux_sym_134 (aux_sym_7240 τ₀ i f) ≤ f := by
  classical
  unfold AuxNs3964.aux_sym_134 aux_sym_7240
  calc (∑ τ, ∑ j ∈ Finset.range E.aux_sym_7328, if τ = τ₀ ∧ j = i then f else 0)
      ≤ ∑ τ, if τ = τ₀ then f else 0 := by
        refine Finset.sum_le_sum fun τ _ => ?_
        by_cases h : τ = τ₀
        · rw [if_pos h]
          calc (∑ j ∈ Finset.range E.aux_sym_7328, if τ = τ₀ ∧ j = i then f else 0)
              ≤ ∑ j ∈ Finset.range E.aux_sym_7328, if j = i then f else 0 :=
                Finset.sum_le_sum fun j _ => by
                  by_cases hj : j = i
                  · simp [h, hj]
                  · simp [hj]
            _ ≤ f := by
                rw [Finset.sum_ite_eq']
                split_ifs <;> simp
        · simp [h]
    _ ≤ f := by
        rw [Finset.sum_ite_eq']
        simp

theorem aux_le_lem_877 (F : E.AuxNs6642) : E.aux_sym_134 (auxDef_11894 F) ≤ F.f + F.r := by
  have h1 := le_of_alg_hom_lem_70 E F.τ F.i F.f
  have h2 := le_of_alg_hom_lem_70 E F.V.1 F.V.2 F.r
  have he : E.aux_sym_134 (auxDef_11894 F) = E.aux_sym_134 (aux_sym_7240 F.τ F.i F.f) + E.aux_sym_134 (aux_sym_7240 F.V.1 F.V.2 F.r) := by
    simp only [AuxNs3964.aux_sym_134, auxDef_11894, Pi.add_apply, Finset.sum_add_distrib]
  omega

theorem alg_hom_card_le_lem_5 (F : E.AuxNs6642) :
    E.aux_sym_134 (auxDef_11789 F) ≤ Fintype.card (L ≃ₐ[ℚ] L) * (E.aux_sym_7328 * F.r) := by
  unfold AuxNs3964.aux_sym_134
  calc (∑ τ, ∑ j ∈ Finset.range E.aux_sym_7328, auxDef_11789 F τ j) ≤ ∑ h_step_19962 : L ≃ₐ[ℚ] L, ∑ _j ∈ Finset.range E.aux_sym_7328, F.r :=
        Finset.sum_le_sum fun τ _ => Finset.sum_le_sum fun j _ => le_of_alg_hom_lem_60 F τ j
    _ = _ := by simp

theorem le_of_alg_hom_lem_65 (F : E.AuxNs6642) (V : (L ≃ₐ[ℚ] L) × ℕ) : E.algHomFinsetSumDef_4 (auxDef_11789 F) V ≤ F.r := by
  classical
  unfold AuxNs3964.algHomFinsetSumDef_4
  calc (∑ x ∈ (Finset.univ ×ˢ Finset.range E.aux_sym_7328).filter (fun x => E.auxDef_12773 x = V), auxDef_11789 F x.1 x.2)
      ≤ ∑ x ∈ (Finset.univ ×ˢ Finset.range E.aux_sym_7328).filter (fun x => E.auxDef_12773 x = V),
          if V = x then F.r else 0 := by
        refine Finset.sum_le_sum fun x hx => ?_
        have hx' := (Finset.mem_filter.mp hx).2
        unfold auxDef_11789
        split_ifs with h1 h2
        · exact le_rfl
        · exfalso
          have e : E.auxDef_12773 x = x := by simpa only [Prod.mk.eta] using h1.2.1
          exact h2 (hx'.symm.trans e)
        · exact Nat.zero_le _
        · exact le_rfl
    _ ≤ F.r := by
        rw [Finset.sum_ite_eq]
        split_ifs <;> simp

theorem le_of_alg_hom_lem_56 (f : AuxNs2220 L) (V : (L ≃ₐ[ℚ] L) × ℕ) : E.algHomFinsetSumDef_4 f V ≤ E.aux_sym_134 f := by
  classical
  unfold AuxNs3964.algHomFinsetSumDef_4 AuxNs3964.aux_sym_134
  rw [← Finset.sum_product' (f := fun τ j => f τ j)]
  exact Finset.sum_le_sum_of_subset (Finset.filter_subset _ _)

theorem aux_le_lem_3526 (E : AuxNs3964 L) : (4 : ℝ) ≤ E.Z := by
  have h1 : (1 : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) := by exact_mod_cast Fintype.card_pos
  linarith [MeasurableMeasureNs12.alg_hom_card_le_lem_4 E]

end Lemmas

theorem aux_decl_356 : ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs6642,
    (∀ τ j μ, F.c τ j μ ≤ E.aux_sym_205 (auxDef_11789 F) τ j μ) ∧ E.algHomDef_125 (auxDef_11894 F) (auxDef_11789 F) ∧
      (∀ V, E.algHomFinsetSumDef_4 (auxDef_11894 F) V ≤ 2 * F.r) ∧ (∀ V, E.algHomFinsetSumDef_4 (auxDef_11789 F) V ≤ 2 * F.r) ∧
      ((E.aux_sym_134 (auxDef_11894 F) + E.aux_sym_134 (auxDef_11789 F) : ℕ) : ℝ) ≤ E.Z ^ 3 ∧ (∀ τ j, auxDef_11894 F τ j ≤ F.m) ∧
      ∀ τ j, auxDef_11789 F τ j ≤ F.m := by
  refine ⟨0, fun E _ F => ?_⟩
  have hf := F.aux_sym_1246
  have hr := F.r_le
  refine ⟨le_of_alg_hom_lem_85 F, aux_lem_30761 F, fun V => ?_, fun V => ?_, ?_, fun τ j => (le_of_alg_hom_lem_69 F τ j).trans hr,
    fun τ j => (le_of_alg_hom_lem_60 F τ j).trans hr⟩
  · have := (le_of_alg_hom_lem_56 (auxDef_11894 F) V).trans (aux_le_lem_877 F)
    omega
  · have := le_of_alg_hom_lem_65 F V
    omega
  · have aux_sym_5944 := aux_le_lem_3526 E
    have hG := MeasurableMeasureNs12.alg_hom_card_le_lem_4 E
    have hK := MeasurableMeasureNs12.aux_le_lem_3717 E
    have hs := aux_le_lem_877 F
    have hg := alg_hom_card_le_lem_5 F
    have h_step_38147 := F.fld_90
    have hrR : (F.r : ℝ) ≤ F.m := by exact_mod_cast hr
    have hfR : (F.f : ℝ) ≤ F.r := by exact_mod_cast hf
    have h_step_2664 : (E.aux_sym_134 (auxDef_11894 F) : ℝ) ≤ F.f + F.r := by exact_mod_cast hs
    have h_step_52882 : (E.aux_sym_134 (auxDef_11789 F) : ℝ) ≤ Fintype.card (L ≃ₐ[ℚ] L) * (E.aux_sym_7328 * F.r) := by exact_mod_cast hg
    have hr0 : (0 : ℝ) ≤ F.r := Nat.cast_nonneg _
    have hK0 : (0 : ℝ) ≤ E.aux_sym_7328 := Nat.cast_nonneg _
    have hKr : (E.aux_sym_7328 : ℝ) * F.r ≤ E.Z / 2 * E.Z := mul_le_mul hK (hrR.trans h_step_38147) hr0 (by linarith)
    have h_step_23861 : (Fintype.card (L ≃ₐ[ℚ] L) : ℝ) * (E.aux_sym_7328 * F.r) ≤ E.Z / 4 * (E.Z / 2 * E.Z) :=
      mul_le_mul hG hKr (mul_nonneg hK0 hr0) (by linarith)
    push_cast
    nlinarith

theorem aux_decl_158 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k' : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ F : E.AuxNs6642,
    E.AuxNs2658 F.m (2 * F.r) (E.Z ^ k')⁻¹ F.c ∧ E.AuxNs2658 F.m (2 * F.r) (E.Z ^ k')⁻¹ F.y := by
  intro k'
  obtain ⟨c, hc⟩ := AuxNs3964.aux_le_lem_2430 hH k'
  refine ⟨c, fun E hE F => ?_⟩
  have aux_sym_5944 := aux_le_lem_3526 E
  have h_step_38147 := F.fld_90
  have hrR : (F.r : ℝ) ≤ F.m := by exact_mod_cast F.r_le
  have h_step_27763 : ((2 * F.r : ℕ) : ℝ) ≤ E.Z ^ 3 := by
    have h_step_25315 : (F.r : ℝ) ≤ E.Z := hrR.trans h_step_38147
    have h3 : 2 * E.Z ≤ E.Z ^ 3 := by
      have e : E.Z ^ 3 = E.Z ^ 2 * E.Z := by ring
      rw [e]
      exact mul_le_mul_of_nonneg_right (by nlinarith) (by linarith)
    push_cast
    linarith
  have hf := F.aux_sym_1246
  have hr := F.r_le
  constructor
  · exact hc E hE F.m (2 * F.r) _ (auxDef_11789 F) F.fld_1701 F.fld_90 F.m_le_n h_step_27763
      (fun τ j => (le_of_alg_hom_lem_60 F τ j).trans hr) (aux_lem_24067 F) (le_of_alg_hom_lem_85 F)
      (fun V => (le_of_alg_hom_lem_65 F V).trans (by omega))
  · have h_step_32633 : ∀ τ j, aux_sym_7240 F.τ F.i F.f τ j ≤ F.m := fun τ j => by
      simp only [aux_sym_7240]
      split_ifs
      · omega
      · exact Nat.zero_le _
    have key := hc E hE F.m (2 * F.r) (MeasureGaloisNs34.aux_sym_2517 (aux_sym_7240 F.τ F.i F.f)) (aux_sym_7240 F.τ F.i F.f)
      F.fld_1701 F.fld_90 F.m_le_n h_step_27763 h_step_32633
      (by rw [MeasureGaloisNs34.aux_eq_lem_3587]; exact AuxNs3630.aux_sym_7704 E h_step_32633)
      (fun τ j μ => by rw [MeasureGaloisNs34.aux_eq_lem_3587])
      (fun V => ((le_of_alg_hom_lem_56 _ V).trans (le_of_alg_hom_lem_70 E _ _ _)).trans (by omega))
    rw [MeasureGaloisNs34.aux_eq_lem_3587] at key
    exact key

end aux_sym_10207.AuxNs3964.AuxNs2255.MeasureGaloisNs

end
