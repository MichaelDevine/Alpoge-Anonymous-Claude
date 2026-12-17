module

public import Proofs.Measure.MeasureGaloisNumberField121
public import Proofs.Measure.MeasureGaloisNumberFieldLe172
public import Proofs.Measure.MeasurableMeasureGalois7

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs2213.AuxNs4336.AuxNs3976
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

open Classical in
theorem aux_exists_lem_258 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c → ∀ (F : E.AuxNs1635) (j : ℕ),
    E.AuxNs2658 F.m' F.r (E.Z ^ k)⁻¹ (F.e j) := by
  intro k
  obtain ⟨c, hc⟩ := AuxNs3964.aux_le_lem_2430 hH k
  refine ⟨c, fun E hE F j => ?_⟩
  let v : AuxNs3964.AuxNs4072 L := fun τ' i' k' =>
    if τ' = F.τ ∧ i' = F.i then (F.α (k' + j) / (E.A : ℝ)).toNNReal else 0
  let f : AuxNs3964.AuxNs2220 L := fun τ' i' => if τ' = F.τ ∧ i' = F.i then F.r else 0
  have aux_sym_5944 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have hβ : 0 < E.g.β := E.g.fld_2271
  have hA : (E.A : ℝ) = E.g.β * E.Z := by
    simp only [AuxNs3964.A]
    exact Real.coe_toNNReal _ (mul_pos hβ (lt_of_lt_of_le one_pos aux_sym_5944)).le
  have h_step_51935 : 0 < (E.A : ℝ) := by rw [hA]; exact mul_pos hβ (lt_of_lt_of_le one_pos aux_sym_5944)
  have aux_sym_6589 : E.aux_sym_8338 v = F.e j := by
    funext τ' k' μ
    simp only [AuxNs3964.aux_sym_8338, AuxNs3964.AuxNs1635.e, AuxNs3964.algHomIndicatorDef, v]
    by_cases hτ : τ' = F.τ
    · subst hτ
      rw [if_pos rfl, Finset.sum_eq_single_of_mem F.i (Finset.mem_range.2 F.aux_sym_5094)]
      · simp
      · intro b _ hb
        simp [hb]
    · simp [hτ]
  have hm' : 1 ≤ F.m' := le_trans F.fld_1701 F.aux_sym_2600
  rw [← aux_sym_6589]
  refine hc E hE F.m' F.r v f hm' F.fld_2145 F.fld_2649 ?_ ?_ ?_ ?_ ?_
  · have h1 : (F.r : ℝ) ≤ F.m' := by exact_mod_cast F.r_le
    have h2 : E.Z ≤ E.Z ^ 3 := by
      calc E.Z = E.Z ^ 1 := (pow_one _).symm
        _ ≤ E.Z ^ 3 := pow_le_pow_right₀ aux_sym_5944 (by norm_num)
    linarith [F.fld_2145]
  · intro τ' i'
    simp only [f]
    split_ifs
    · exact F.r_le
    · exact Nat.zero_le _
  · rw [aux_sym_6589]
    exact AuxNs2764.AuxNs1879.aux_lem_20776 F j
  · rw [aux_sym_6589]
    intro τ' k' μ
    simp only [AuxNs3964.AuxNs1635.e, AuxNs3964.algHomIndicatorDef, AuxNs3964.aux_sym_205]
    by_cases hτ : τ' = F.τ
    · subst hτ
      rw [if_pos rfl]
      refine le_trans ?_ (Finset.single_le_sum (f := fun j' => if k' < f F.τ j' then
        (E.aux_sym_3794 j').indicator 1 μ else 0) (fun _ _ => zero_le) (Finset.mem_range.2 F.aux_sym_5094))
      simp only [f, and_self, if_true]
      by_cases hk : k' < F.r
      · rw [if_pos hk]
        refine mul_le_of_le_one_left zero_le ?_
        rw [Real.toNNReal_le_one, div_le_one h_step_51935, hA]
        exact le_trans (F.aux_sym_2839 _) (F.fld_1136 _)
      · rw [F.fld_223 (k' + j) (by omega)]
        simp
    · rw [if_neg hτ]
      exact zero_le
  · intro V
    unfold AuxNs3964.algHomFinsetSumDef_4
    have hf : ∀ x : (L ≃ₐ[ℚ] L) × ℕ, f x.1 x.2 = if x = (F.τ, F.i) then F.r else 0 := by
      intro x
      simp only [f, Prod.ext_iff]
    simp only [hf]
    rw [Finset.sum_ite_eq']
    split_ifs <;> simp

end aux_sym_10207.AuxNs3964.AuxNs2213.AuxNs4336.AuxNs3976

end
