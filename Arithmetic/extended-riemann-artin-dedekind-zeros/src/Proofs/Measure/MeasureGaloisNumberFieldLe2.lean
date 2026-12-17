module

public import Proofs.Measure.MeasureGaloisNumberField154
public import Proofs.Measure.MeasurableMeasureGalois2
public import Proofs.Measure.MeasureGaloisNumberFieldEqZero13
public import Proofs.Measure.MeasureGaloisNumberFieldLe226
public import Proofs.Measure.MeasureGaloisNumberFieldNeZero
public import Proofs.Measure.MeasureGaloisNumberFieldNeZero3

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators NumberField NNReal
namespace aux_sym_10207.AuxNs3964
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 AuxNs355 aux_sym_9833 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem aux_le_lem_2263 (E : AuxNs3964 L) (k : ℕ) : 3 * (E.g.β * (E.Z ^ (k + 2))⁻¹) ≤ E.g.β * (E.Z ^ k)⁻¹ := by
  have aux_sym_5944 : (100 : ℝ) ≤ E.Z := E.aux_sym_5516
  have h_step_45489 : 0 < E.Z ^ k := pow_pos (by linarith) k
  have h3 : 3 * (E.Z ^ (k + 2))⁻¹ ≤ (E.Z ^ k)⁻¹ := by
    rw [pow_add, mul_inv, ← mul_assoc, mul_comm (3 : ℝ), mul_assoc]
    refine mul_le_of_le_one_right (inv_nonneg.2 h_step_45489.le) ?_
    rw [← div_eq_mul_inv, div_le_one (by positivity)]
    nlinarith
  have hβ : 0 ≤ E.g.β := E.g.fld_2271.le
  nlinarith [mul_le_mul_of_nonneg_left h3 hβ]

theorem alg_hom_exp_ne_zero_lem_2 (hH : AuxNs305.expNnrealDef_4 L) : ∀ k : ℕ, ∃ c : ℕ, ∀ E : AuxNs3964 L, E.AuxNs149 c →
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] (f : ι → AuxNs2220 L) (n m F : ℕ) (Λ : ℝ) (q : ℕ) [NeZero q]
      (X : aux_sym_1797 → aux_sym_8728 E.w.D q) (a : ι) (τ : L ≃ₐ[ℚ] L) (i : ℕ), E.AlgHomStruct2 f n m F Λ → f a τ i ≠ 0 →
      aux_sym_7570 E.w E.sc m q → E.auxDef_6628 m (2 * F) q → (q : ℝ) * E.Υ ≤ Real.exp (E.Z ^ 2) → AuxNs2909 X →
      E.auxDef_5233 * ∑ j ∈ Finset.range (f a τ i), E.algHomDef_200 (sumDef_185 f) (E.auxDef_12773 (τ, i)) (E.auxDef_2186 i) j -
          (Real.sqrt E.N₁)⁻¹ * aux_sym_2804 (E.ℛ.aux_sym_3555 (E.aux_sym_205 (aux_sym_7240 τ i (f a τ i))) q X) *
            aux_sym_2804 (E.finsetDef_11 (E.algHomDef_215 (sumDef_185 f) (E.auxDef_12773 (τ, i))) F X) - E.g.β * (E.Z ^ k)⁻¹ ≤
        E.S.b (E.ℛ.aux_sym_3555 (E.aux_sym_205 (aux_sym_7240 τ i (f a τ i))) q X)
          (E.S.aux_sym_344 (E.A • E.ℛ.aux_sym_3555 (E.aux_sym_8338 (E.algHomDef_114 (E.algHomDef_215 (sumDef_185 f)) F)) q X)) := by
  classical
  intro k
  obtain ⟨c₁, h₁⟩ := AuxNs5578.alg_hom_exp_ne_zero_lem hH (k + 2)
  obtain ⟨c₂, h₂⟩ := aux_decl_435 hH (k + 2)
  obtain ⟨c₃, h₃⟩ := AuxNs5578.alg_hom_exp_ne_zero_lem_4 hH (k + 2)
  refine ⟨max (max c₁ c₂) (max c₃ 1), fun E hE ι _ _ f n m F Λ q _ X a τ i hI aux_sym_8343 h_step_12497 h_step_52402 h_step_4337 hX => ?_⟩
  have h_step_20940 : E.AuxNs149 c₁ := hE.mono (le_trans (le_max_left _ _) (le_max_left _ _))
  have h_step_26162 : E.AuxNs149 c₂ := hE.mono (le_trans (le_max_right _ _) (le_max_left _ _))
  have h_step_29921 : E.AuxNs149 c₃ := hE.mono (le_trans (le_max_left _ _) (le_max_right _ _))
  have hc1 : 1 ≤ max (max c₁ c₂) (max c₃ 1) := le_trans (le_max_right _ _) (le_max_right _ _)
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
    have h2 : E.Z ≤ E.Z ^ max (max c₁ c₂) (max c₃ 1) := le_self_pow₀ aux_sym_1266 (by omega)
    exact h1.trans (E.pow_le.trans (h2.trans hE.2.1))
  have h_step_20863 : f a τ i ≤ F := by
    calc f a τ i ≤ sumDef_185 f τ i := Finset.single_le_sum (fun b _ => Nat.zero_le (f b τ i)) (Finset.mem_univ a)
      _ ≤ E.algHomFinsetSumDef_4 (sumDef_185 f) (E.auxDef_12773 (τ, i)) := by
          unfold algHomFinsetSumDef_4
          have aux_sym_3668 : (τ, i) ∈ (Finset.univ ×ˢ Finset.range E.aux_sym_7328).filter
              (fun x : (L ≃ₐ[ℚ] L) × ℕ => E.auxDef_12773 x = E.auxDef_12773 (τ, i)) := Finset.mem_filter.2 ⟨hmem, rfl⟩
          exact Finset.single_le_sum (f := fun x : (L ≃ₐ[ℚ] L) × ℕ => sumDef_185 f x.1 x.2)
            (fun _ _ => Nat.zero_le _) aux_sym_3668
      _ ≤ F := hI.aux_sym_2897 _
  have hm1 : 1 ≤ m := hI.aux_sym_1418.trans hI.n_le_m
  have e₁ := h₁ E h_step_20940 f n m F Λ q X a τ i hI aux_sym_8343 h_step_12497 h_step_52402 h_step_4337 hX
  have e₂ := h₂ E h_step_26162 m F q (E.algHomDef_215 (sumDef_185 f) (E.auxDef_12773 (τ, i))) τ i (f a τ i) X hm1 hI.fld_2323
    hI.fld_90 hI.aux_sym_2600 (E.le_of_alg_hom_lem_59 (sumDef_185 f) hV).1
    (fun j => (E.le_of_alg_hom_lem_15 hI hV j).trans hI.fld_872)
    (fun j hj => E.eq_zero_of_alg_hom_lem_38 (sumDef_185 f) hV ((hI.aux_sym_2897 _).trans hj))
    (fun j _ => (E.eq_zero_of_alg_hom_lem_26 (sumDef_185 f) hf h_step_44540 hV j).1)
    (fun j => (E.eq_zero_of_alg_hom_lem_26 (sumDef_185 f) hf h_step_44540 hV j).2) h_step_24643 h_step_20863 h_step_12497 h_step_52402 h_step_4337 hX
  have e₃ := h₃ E h_step_29921 f n m F Λ q X a τ i hI aux_sym_8343 h_step_12497 h_step_52402 h_step_4337 hX
  have e₄ := aux_le_lem_2263 E k
  linarith

end aux_sym_10207.AuxNs3964

end
