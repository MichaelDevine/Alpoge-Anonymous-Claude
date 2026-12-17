module
public import Proofs.Measure.MeasureZmodLog8
public import Proofs.Measure.MeasureZmodEventuallyEq4
public import Proofs.Measure.MeasureDistLogExists
public import Proofs.Measure.MeasureZmodFilter46
public import Proofs.Measure.MeasureZmodDist39

@[expose] public section

open MeasureTheory
open scoped NNReal BigOperators

noncomputable section

namespace aux_sym_10207.AuxNs200.AuxNs1422

open aux_sym_9833 aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10207.AuxNs207 aux_sym_10207.AuxNs829 aux_sym_10207.AuxNs200

theorem log_sqrt_le_lem_62 : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_step_38513 US zc : ℝ} {aux_sym_3342 : ℕ} [NeZero aux_sym_3342],
    aux_sym_25 h η β r k₀ → AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 →
    h_step_38513 ≤ Real.log aux_sym_3342 → Real.log aux_sym_3342 ≤ US →
    ∀ J : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc aux_sym_3342 ((auxDef_11121 (β := β) h η k₀ x).aux_sym_3831 h η),
      ∃ aux_sym_2506 : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc aux_sym_3342 (aux_sym_8570 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)),
        aux_sym_7087 (AuxStruct302.smul (aux_sym_3513 β r : ℝ≥0) (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302)) (aux_sym_86.zmodNnrealDef_29 (2 * r : ℝ≥0) aux_sym_2506)
          ((aux_sym_3513 β r : ℝ) * aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r))) := by
  obtain ⟨c, hc⟩ := AuxNs3270.log_sqrt_le_lem_24
  exact ⟨c, fun hN hR hlo aux_sym_10764 J => hc hN hR hlo aux_sym_10764 J⟩

theorem nnreal_lem_23 {h η β : ℝ} {r : ℕ} {k₀ : ℤ} (hN : aux_sym_25 h η β r k₀) (hr : 1 ≤ r) (i : ℕ) :
    aux_sym_86.nnrealDef_5 (Φ := Unit) (r := aux_sym_637 β r) (2 * r : ℝ≥0) (fun b => aux_sym_8570 h η β r k₀ i (b.2 : ℕ)) () =
        AuxNs214.nnrealDef_146 (aux_sym_637 β r) ((aux_sym_9583 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i)).aux_sym_3831 h η)
          ((aux_sym_6792 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i)).aux_sym_3831 h η) ∧
      AuxNs214.nnrealDef_146 (aux_sym_637 β r) ((aux_sym_9583 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i)).aux_sym_3831 h η)
          ((aux_sym_6792 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i)).aux_sym_3831 h η) =
        fun l : Fin (aux_sym_637 β r + 1) => (aux_sym_3513 β r : ℝ≥0) • (AuxNs1422 h η β r k₀ (AuxNs259.auxDef_13334 r η k₀ i) (l : ℕ)).aux_sym_3831 h η := by
  have hr' : (1 : ℝ≥0) ≤ r := by exact_mod_cast hr
  have h_step_27763 : (0 : ℝ≥0) < 2 * r := mul_pos two_pos (lt_of_lt_of_le one_pos hr')
  refine ⟨?_, ?_⟩
  · funext l j μ
    simp only [aux_sym_86.nnrealDef_5, aux_sym_8570, nnrealDef_110, AuxNs214.nnrealDef_146, Pi.smul_apply, smul_eq_mul, aux_sym_2427.aux_sym_3831]
    split_ifs with hμ
    · have hd : ((aux_sym_637 β r - (l : ℕ) : ℕ) : ℝ≥0) + 2 * r ≠ 0 := (add_pos_of_nonneg_of_pos (by positivity) h_step_27763).ne'
      rw [mul_div_cancel₀ _ hd]
    · simp
  · funext l j μ
    simp only [AuxNs214.nnrealDef_146, AuxNs1422, aux_sym_2427.aux_sym_3831, Pi.smul_apply, smul_eq_mul]
    split_ifs with hμ
    · have hρ : (aux_sym_3513 β r : ℝ≥0) ≠ 0 := by
        unfold aux_sym_3513
        exact_mod_cast (by omega : aux_sym_637 β r + 2 * r ≠ 0)
      rw [mul_div_cancel₀ _ hρ]
    · simp

theorem sqrt_nnreal_exists_lem_2 : ∃ c : ℕ, ∀ {w : aux_sym_9833.AuxNs1686} {sc : AuxStruct286} {h η β : ℝ} {r : ℕ} {Φ : Type} [Fintype Φ]
    [DecidableEq Φ] {k₀ : ℤ} {Θ z lo U h_step_38513 US zc : ℝ} {aux_sym_3342 Q : ℕ} [NeZero aux_sym_3342] [NeZero Q],
    aux_sym_25 h η β r k₀ → AuxNs1240 c Θ w sc h η β r Φ k₀ z lo U h_step_38513 US zc 0 0 0 0 0 → AuxNs6424 β r sc h_step_38513 US aux_sym_3342 Q →
    ∀ J : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc aux_sym_3342 ((auxDef_11121 (Φ := Φ) (β := β) (r := r) h η k₀ x).aux_sym_3831 h η),
      ∃ aux_sym_2506 : ∀ x : aux_sym_4585 Φ β r, w.AuxNs3805 sc aux_sym_3342 (aux_sym_8570 h η β r k₀ (x.1.2 : ℕ) (x.2 : ℕ)),
        aux_sym_7087 (AuxStruct302.smul (aux_sym_3513 β r : ℝ≥0) (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302)) (aux_sym_86.zmodNnrealDef_29 (2 * r : ℝ≥0) aux_sym_2506)
            ((aux_sym_3513 β r : ℝ) * aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r))) ∧
          (∀ v : AuxNs269, aux_sym_7087 (aux_sym_9018 (Φ := Φ) (β := β) (r := r) v Q (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302))
            (AuxStruct302.smul ((aux_sym_3513 β r : ℝ≥0)⁻¹)
              (aux_sym_86.aux_sym_201 (fun _ : aux_sym_4585 Φ β r => Q) v (2 * r : ℝ≥0) (aux_sym_86.zmodNnrealDef_29 (2 * r : ℝ≥0) aux_sym_2506)))
            (aux_sym_7357.aux_decl_302 sc 1 * Real.sqrt (Fintype.card (aux_sym_4585 Φ β r)))) ∧
          ∀ i : Fin 3, AuxNs5581 (aux_sym_9018 (Φ := Φ) (β := β) (r := r) (some (auxDef_8627 i)) Q
            (AuxStruct302.aux_decl_151 fun x => (J x).toAuxStruct96.toAuxStruct302)) (sc.G ^ 2) (2 * aux_sym_7357.aux_decl_302 sc 5) := by
  obtain ⟨c₁, hc₁⟩ := log_sqrt_le_lem_62
  obtain ⟨c₂, hc₂⟩ := MeasureDistNs28.sqrt_nnreal_exists_lem
  refine ⟨max c₁ c₂, ?_⟩
  intro w sc h η β r Φ _ _ k₀ Θ z lo U h_step_38513 US zc aux_sym_3342 Q _ _ hN hR hS J
  obtain ⟨aux_sym_2506, h_step_36052⟩ := hc₁ hN (AuxNs1240.mono (le_max_left _ _) hR) hS.2.1 hS.2.2.1 J
  refine ⟨aux_sym_2506, h_step_36052, fun v => ?_, hc₂ hN (AuxNs1240.mono (le_max_right _ _) hR) hS J aux_sym_2506 h_step_36052⟩
  have hρ : ((aux_sym_3513 β r : ℕ) : ℝ) ≠ 0 := by
    have : aux_sym_3513 β r ≠ 0 := by
      unfold aux_sym_3513
      have := hN.fld_2639
      omega
    exact_mod_cast this
  have hn := aux_sym_7087.smul ((aux_sym_3513 β r : ℝ≥0)⁻¹) (aux_sym_86.of_zmod_nnreal_lem_5 (q' := fun _ : aux_sym_4585 Φ β r => Q) v (2 * r : ℝ≥0) h_step_36052)
  intro X hX
  refine (hn X hX).trans (le_of_eq ?_)
  push_cast
  field_simp

end aux_sym_10207.AuxNs200.AuxNs1422
