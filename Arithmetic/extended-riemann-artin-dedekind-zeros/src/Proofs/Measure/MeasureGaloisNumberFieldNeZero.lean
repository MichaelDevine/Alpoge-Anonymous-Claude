module
public import Proofs.Measure.MeasureGaloisNumberField154
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero35
public import Proofs.Measure.MeasureGaloisNumberFieldLe172
public import Proofs.Measure.MeasureGaloisNumberFieldLe226
public import Proofs.Measure.MeasureGaloisNumberFieldMem2
public import Proofs.Measure.MeasurableMeasureGalois2

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964.AuxNs5578
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem alg_hom_exp_ne_zero_lem (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → AuxNs2220 L) (n m F : ℕ) (Λ : ℝ) (q : ℕ) [NeZero q]
      (X : aux_sym_1797 → aux_sym_8728 E.w.D q) (a : ι) (τ : L ≃ₐ[ℚ] L) (i : ℕ), E.AlgHomStruct2 f n m F Λ → f a τ i ≠ 0 →
      aux_sym_7570 E.w E.sc m q → E.auxDef_6628 m (2 * F) q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → AuxNs2909 X →
      E.auxDef_5233 * ∑ j ∈ Finset.range (f a τ i), E.algHomDef_200 (sumDef_185 f) (E.auxDef_12773 (τ, i)) (E.auxDef_2186 i) j -
          E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.aux_sym_3555 (E.aux_sym_205 (aux_sym_7240 τ i (f a τ i))) q X)
          (E.S.aux_sym_344 (E.finsetDef_11 (E.algHomDef_215 (sumDef_185 f) (E.auxDef_12773 (τ, i))) F X)) := by
  classical
  intro k
  obtain ⟨k', c₁, h₁⟩ := aux_sym_2126 hH k
  obtain ⟨c₂, h₂⟩ := aux_le_lem_2430 hH k'
  refine ⟨max (max c₁ c₂) 1, fun E hE ι _ _ f n m F Λ q _ X a τ i hI aux_sym_8343 h_step_12497 h_step_52402 h_step_4337 hX => ?_⟩
  have h_step_20940 : E.AuxNs149 c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_step_26162 : E.AuxNs149 c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have h_step_24643 : i + E.m₁ < E.aux_sym_7328 := hI.fld_2655 a τ i aux_sym_8343
  have h_step_47289 : i < E.aux_sym_7328 := by omega
  have hmem : (τ, i) ∈ (Finset.univ ×ˢ Finset.range E.aux_sym_7328 : Finset ((L ≃ₐ[ℚ] L) × ℕ)) :=
    Finset.mem_product.2 ⟨Finset.mem_univ _, Finset.mem_range.2 h_step_47289⟩
  have hV : E.auxDef_12773 (τ, i) ∈ E.auxDef_252 := by
    unfold auxDef_252
    exact Finset.mem_image.2 ⟨(τ, i), hmem, rfl⟩
  have hf : ∀ τ' j, sumDef_185 f τ' j ≠ 0 → j + E.m₁ < E.aux_sym_7328 := by
    intro τ' j h
    unfold sumDef_185 at h
    obtain ⟨b, -, hb⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
    exact hI.fld_2655 b τ' j hb
  have h_step_44540 : (E.P : ℝ) ≤ E.sc.T := by
    have hD : Nonempty E.w.D := E.w.ω.index_nonempty
    have hP1 : (1 : ℝ) ≤ E.P := by exact_mod_cast E.p.1.P.prop.one_lt.le
    have h1 : (E.P : ℝ) ≤ (E.P : ℝ) ^ Fintype.card E.w.D := le_self_pow₀ hP1 Fintype.card_ne_zero
    have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
    have h2 : E.Z ≤ E.Z ^ max (max c₁ c₂) 1 := le_self_pow₀ aux_sym_1266 (by omega)
    exact h1.trans (E.pow_le.trans (h2.trans hE.2.1))
  have h_step_13455 : f a τ i ≤ sumDef_185 f τ i :=
    Finset.single_le_sum (fun b _ => Nat.zero_le (f b τ i)) (Finset.mem_univ a)
  have h_step_20863 : f a τ i ≤ F := by
    calc f a τ i ≤ sumDef_185 f τ i := h_step_13455
      _ ≤ E.algHomFinsetSumDef_4 (sumDef_185 f) (E.auxDef_12773 (τ, i)) := by
          unfold algHomFinsetSumDef_4
          have aux_sym_3668 : (τ, i) ∈ (Finset.univ ×ˢ Finset.range E.aux_sym_7328).filter
              (fun x : (L ≃ₐ[ℚ] L) × ℕ => E.auxDef_12773 x = E.auxDef_12773 (τ, i)) := Finset.mem_filter.2 ⟨hmem, rfl⟩
          exact Finset.single_le_sum (f := fun x : (L ≃ₐ[ℚ] L) × ℕ => sumDef_185 f x.1 x.2)
            (fun _ _ => Nat.zero_le _) aux_sym_3668
      _ ≤ F := hI.aux_sym_2897 _
  have h_step_22576 : 1 ≤ m := le_trans hI.aux_sym_1418 hI.n_le_m
  obtain ⟨hpo, hnum⟩ := E.lt_of_alg_hom_lem_10 (τ, i) h_step_47289
  set d := f a τ i with hd
  set V := E.auxDef_12773 (τ, i) with h_step_49860
  let v : AuxNs4072 L := fun τ' j k => if τ' = τ ∧ j = i ∧ k < d then 1 else 0
  have h_step_3006 : E.aux_sym_8338 v = E.aux_sym_205 (aux_sym_7240 τ i d) := by
    funext τ' k μ
    unfold aux_sym_8338 aux_sym_205 aux_sym_7240
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases h1 : τ' = τ <;> by_cases h2 : j = i <;> by_cases h3 : k < d <;> simp [v, h1, h2, h3]
  have aux_sym_6094 : ∀ τ' j, aux_sym_7240 τ i d τ' j ≤ m := by
    intro τ' j
    unfold aux_sym_7240
    split_ifs
    · exact le_trans (hI.depth_le a τ i) hI.n_le_m
    · exact Nat.zero_le _
  have hpc : ∀ τ' j, aux_sym_7240 τ i d τ' j ≤ sumDef_185 f τ' j := by
    intro τ' j
    unfold aux_sym_7240
    split_ifs with h
    · obtain ⟨rfl, rfl⟩ := h
      exact h_step_13455
    · exact Nat.zero_le _
  have h_step_34073 : E.AuxNs2627 m (E.aux_sym_8338 v) q := by
    rw [h_step_3006]; exact E.aux_lem_27419 _ aux_sym_6094 h_step_22576 hI.aux_sym_2600 hI.fld_90 h_step_12497
  have aux_sym_1266 : (1 : ℝ) ≤ E.Z := le_trans (by norm_num) E.aux_sym_5516
  have h_step_39879 : (F : ℝ) ≤ E.Z ^ 3 := by
    have : (F : ℝ) ≤ m := by exact_mod_cast hI.fld_2323
    calc (F : ℝ) ≤ E.Z := this.trans hI.fld_90
      _ ≤ E.Z ^ 3 := le_self_pow₀ aux_sym_1266 (by norm_num)
  have h_step_31698 : E.AuxNs2658 m F (E.Z ^ k')⁻¹ (E.aux_sym_8338 v) :=
    h₂ E h_step_26162 m F v (aux_sym_7240 τ i d) h_step_22576 hI.fld_90 hI.aux_sym_2600 h_step_39879 aux_sym_6094 h_step_34073.2.2.2.1
      (fun τ' j μ => le_of_eq (congrFun (congrFun (congrFun h_step_3006 τ') j) μ)) (fun V' => (E.le_of_alg_hom_lem_14 hpc V').trans (hI.aux_sym_2897 V'))
  obtain ⟨hanti, -⟩ := E.le_of_alg_hom_lem_59 (sumDef_185 f) hV
  have hA : ((E.A : ℝ≥0) : ℝ) = E.g.β * E.Z :=
    Real.coe_toNNReal _ (mul_nonneg E.g.fld_2271.le (le_trans (by norm_num) aux_sym_1266))
  have h_step_2280 : ∀ j, E.algHomDef_215 (sumDef_185 f) V j ≤ E.g.β * E.Z := fun j =>
    (E.le_of_alg_hom_lem_15 hI hV j).trans (hA ▸ hI.fld_872)
  have h_step_41279 : ∀ j, F ≤ j → E.algHomDef_215 (sumDef_185 f) V j = 0 := fun j hj =>
    E.eq_zero_of_alg_hom_lem_38 (sumDef_185 f) hV ((hI.aux_sym_2897 V).trans hj)
  have h_step_40333 : E.aux_sym_6684 (sumDef_185 f) V (E.auxDef_2186 i) ≠ 0 := by
    unfold aux_sym_6684
    rw [if_pos hnum, hpo]
    exact Nat.pos_iff_ne_zero.1 (lt_of_lt_of_le (Nat.pos_of_ne_zero aux_sym_8343) h_step_13455)
  obtain ⟨h_step_45532, hα0, h_step_7471⟩ := E.eq_zero_of_alg_hom_lem_3 (sumDef_185 f) hf h_step_44540 hV hnum h_step_40333
  rw [hpo] at h_step_7471
  have hc := h₁ E h_step_20940 m m F q (E.algHomDef_215 (sumDef_185 f) V) (E.algHomDef_200 (sumDef_185 f) V (E.auxDef_2186 i)) τ i v X h_step_22576
    le_rfl hI.fld_2323 hI.fld_90 hI.aux_sym_2600 h_step_47289 hanti h_step_2280 h_step_41279
    (fun j hj => hα0 j ((hI.aux_sym_2897 V).trans hj)) h_step_45532 h_step_7471 h_step_34073 h_step_31698 (E.aux_lem_6145 h_step_52402) h_step_4337 hX
  have hsum : ∑ j ∈ Finset.range F, E.algHomDef_200 (sumDef_185 f) V (E.auxDef_2186 i) j * (v τ i j : ℝ) =
      ∑ j ∈ Finset.range d, E.algHomDef_200 (sumDef_185 f) V (E.auxDef_2186 i) j := by
    rw [← Finset.sum_range_add_sum_Ico _ h_step_20863]
    have e1 : ∑ j ∈ Finset.range d, E.algHomDef_200 (sumDef_185 f) V (E.auxDef_2186 i) j * (v τ i j : ℝ) =
        ∑ j ∈ Finset.range d, E.algHomDef_200 (sumDef_185 f) V (E.auxDef_2186 i) j :=
      Finset.sum_congr rfl fun j hj => by simp [v, Finset.mem_range.1 hj]
    have e2 : ∑ j ∈ Finset.Ico d F, E.algHomDef_200 (sumDef_185 f) V (E.auxDef_2186 i) j * (v τ i j : ℝ) = 0 :=
      Finset.sum_eq_zero fun j hj => by simp [v, not_lt.2 (Finset.mem_Ico.1 hj).1]
    rw [e1, e2, add_zero]
  rw [hsum, h_step_3006] at hc
  exact hc

end aux_sym_10207.AuxNs3964.AuxNs5578

end
