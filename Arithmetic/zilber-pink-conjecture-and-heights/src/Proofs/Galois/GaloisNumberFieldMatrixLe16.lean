module
public import Proofs.Measure.MeasureIntegralGalois24
public import Proofs.Measure.MeasurableMeasureGalois14
public import Proofs.Galois.GaloisNumberFieldLogLe12
public import Proofs.Galois.GaloisNumberFieldAlgHomLe59
public import Proofs.Galois.GaloisNumberFieldAlgHomLe74
public import Proofs.Galois.GaloisNumberFieldMatrixLe15
public import Proofs.Galois.GaloisNumberFieldAlgHom42
public import Proofs.Measure.MeasureGaloisNumberFieldLe380
public import Proofs.Measure.MeasureGaloisNumberFieldLe404
public import Proofs.Measure.MeasureGaloisNumberFieldLe382
public import Proofs.Measure.MeasureGaloisNumberFieldLe344

namespace aux_sym_4249.aux_sym_6157
end aux_sym_4249.aux_sym_6157
open aux_sym_4249.aux_sym_6157

@[expose] public section

noncomputable section
open scoped NNReal NumberField
namespace aux_sym_9833.Field.AuxNs305
open aux_sym_4249 aux_sym_4249.aux_sym_1256 aux_sym_10020 aux_sym_10033 aux_sym_9833.Field

variable {L : Type} [Field L] [NumberField L] [IsGalois ℚ L]

theorem finset_card_le_lem_23 (hH : expNnrealDef_4 L) :
    ∃ c : ℕ, ∀ (w : AuxNs1686 L) (sc : AuxStruct286) (g : aux_sym_6503), w.AuxNs3444 c sc g →
    ∀ (σ₀ σ₁ : Type) [Fintype σ₀] [DecidableEq σ₀] [Fintype σ₁] [DecidableEq σ₁]
      (h_step_41925 h_step_39495 : Type) [Fintype h_step_41925] [DecidableEq h_step_41925] [Fintype h_step_39495] [DecidableEq h_step_39495]
      (N : ℕ) [NeZero N] (aux_sym_4014 : σ₀ ⊕ σ₁ → ℕ) [∀ γ, NeZero (aux_sym_4014 γ)] (aux_sym_7877 : AuxNs4655 w sc g c σ₀ σ₁ h_step_41925 h_step_39495 N aux_sym_4014)
      (F : Finset (𝓞 L)), F.card ≤ 2 → Nonempty (NumberFieldDistExpStruct aux_sym_7877 F) := by
  classical
  obtain ⟨c', h_step_14888, hL⟩ := alg_hom_zmod_le_of_galois_lem hH
  refine ⟨2000 * (c' + 100), ?_⟩
  intro w sc g h_step_4520 σ₀ σ₁ _ _ _ _ h_step_41925 h_step_39495 _ _ _ _ N _ aux_sym_4014 _ aux_sym_7877 F hF
  have hT : (100 : ℝ) ≤ sc.T := sc.aux_sym_5686
  have aux_sym_4786 : (0 : ℝ) < sc.T := by linarith
  have aux_sym_9572 : (1 : ℝ) ≤ sc.T := by linarith
  have hω : w.AuxStruct101 sc.ω := h_step_4520.2.2.1.aux_sym_1790
  have aux_sym_10160 : w.aux_sym_9065 ≤ sc.T := by
    rcases le_or_gt w.aux_sym_9065 1 with h | h
    · linarith
    · exact (le_self_pow₀ h.le (by norm_num : (10 : ℕ) ≠ 0)).trans h_step_4520.2.2.2
  obtain ⟨k, h_step_4589⟩ : ∃ k : ℕ, k = ⌈sc.T ^ 60⌉₊ := ⟨_, rfl⟩
  have h_step_4343 : (k : ℝ) ≤ sc.T ^ 61 := by
    have h1 := Nat.ceil_lt_add_one (by positivity : (0 : ℝ) ≤ sc.T ^ 60)
    have h2 : 100 * sc.T ^ 60 ≤ sc.T ^ 61 := by
      rw [pow_succ]; nlinarith only [pow_pos aux_sym_4786 60, hT]
    have h3 : (1 : ℝ) ≤ sc.T ^ 60 := one_le_pow₀ aux_sym_9572
    rw [h_step_4589]; linarith only [h1, h2, h3]
  obtain ⟨cN, h_step_55393, hcb⟩ := le_of_finset_card_lem_2 k F hF
  have h_step_34429 : w.AuxNs3444 c' sc g := AuxNs1686.AuxNs3444.mono w (by omega) h_step_4520
  have h_step_10953 : 1 ≤ g.β := (one_le_pow₀ aux_sym_9572).trans h_step_4520.1.2.2.2.1
  have h_step_45884 : 1 ≤ g.β * sc.T := one_le_mul_of_one_le_of_one_le h_step_10953 aux_sym_9572
  have h_step_33655 : 0 ≤ sc.Y := by
    obtain ⟨P, hP⟩ : sc.ω.S.Nonempty := by
      by_contra hS
      rw [Finset.not_nonempty_iff_eq_empty] at hS
      have := AuxNs26.sum_eq_of_finset_lem_168 sc.ω (le_refl sc.ω.S)
      rw [hS, Finset.sum_empty] at this
      norm_num at this
    have := (sc.aux_sym_7862 P hP).2
    have : (0 : ℝ) ≤ (P : ℕ) := Nat.cast_nonneg _
    linarith
  let h_step_55508 : AuxNs4655 w sc g c' σ₀ σ₁ h_step_41925 h_step_39495 N aux_sym_4014 :=
    { aux_sym_7877 with
      log_card_fld_3 := fun γ => ⟨le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ h_step_45884 (by omega))
          (by positivity)) (aux_sym_7877.log_card_fld_3 γ).1, (aux_sym_7877.log_card_fld_3 γ).2⟩
      log_card_fld_4 := ⟨le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ aux_sym_9572 (by omega)) (Nat.cast_nonneg _))
          aux_sym_7877.log_card_fld_4.1, aux_sym_7877.log_card_fld_4.2⟩ }
  have aux_sym_9320 := fun v : Fin k => hL w sc g h_step_34429 hω aux_sym_10160 σ₀ σ₁ h_step_41925 h_step_39495 N aux_sym_4014 h_step_55508 k h_step_4343 (cN v)
    (abs_le.mpr ⟨(hcb v).1, by linarith [(hcb v).2.1]⟩)
  choose z h_step_45221 hzint h_step_11302 h_step_52892 using aux_sym_9320
  let D : aux_sym_10033.AuxStruct29 w.W.M k :=
    { g := fun v => toF (auxDef_653 ((cN v : ℤ) : 𝓞 L))
      det := fun v => by simp [auxDef_653, Matrix.det_fin_two]
      aux_sym_6434 := fun v v' hvv' => by
        intro hc
        apply hvv'
        apply h_step_55393
        simp [auxDef_653] at hc
        first
          | exact_mod_cast hc
          | exact_mod_cast hc.symm
      z := z
      R := fun _ => aux_sym_7877.R₀
      int := hzint }
  have hg : ∀ v, D.g v = toF (auxDef_653 ((cN v : ℤ) : 𝓞 L)) := fun v => rfl
  have hR : ∀ v, D.R v = aux_sym_7877.R₀ := fun v => rfl
  obtain ⟨hI, -⟩ := AuxNs3284.alg_hom_card_le_of_zmod_lem_2 h_step_14888 le_rfl h_step_4520 aux_sym_7877 h_step_4589 cN h_step_55393
    (fun v => ⟨(hcb v).1, (hcb v).2.1⟩) D hg hR h_step_45221 h_step_11302 h_step_52892
  obtain ⟨hnz, aux_sym_6672, aux_sym_4448, hfl, hsq, h_step_1806⟩ := AuxNs3284.card_le_lem_205 h_step_14888 le_rfl h_step_4520 aux_sym_7877 h_step_4589 hI
  have hneg := AuxNs3284.sum_le_lem_125 h_step_14888 le_rfl h_step_4520 aux_sym_7877 h_step_4589 hI
  have h_step_47938 := AuxNs3284.aux_ne_zero_lem_109 h_step_14888 le_rfl h_step_4520 aux_sym_7877 h_step_4589 hI
  have hfp := AuxNs3284.number_field_dist_le_lem h_step_14888 le_rfl h_step_4520 aux_sym_7877 h_step_4589 hI
  have hfi := AuxNs3284.dist_nnreal_le_lem_6 h_step_14888 le_rfl h_step_4520 aux_sym_7877 h_step_4589 hI
  have he0 := sc.aux_sym_1729
  have h_step_30965 : (1 : ℝ) ≤ sc.T ^ 900 := one_le_pow₀ aux_sym_9572
  have h_step_44948 : sc.e ≤ (sc.T ^ 900)⁻¹ :=
    h_step_4520.1.1.1.trans (inv_anti₀ (by positivity) (pow_le_pow_right₀ aux_sym_9572 (by omega)))
  have he1 : sc.e ≤ 1 := h_step_44948.trans (inv_le_one_of_one_le₀ h_step_30965)
  have h_step_1097 : sc.τ ≤ sc.e := by
    have h1 : sc.e / sc.T ≤ sc.e := div_le_self he0.le aux_sym_9572
    have h2 : 0 ≤ sc.e / sc.T := by positivity
    exact sc.fld_2523.trans ((pow_le_of_le_one h2 (h1.trans he1) (by norm_num)).trans h1)
  have h3 : 3 * (sc.τ / 4) ≤ (sc.T ^ 900)⁻¹ := by linarith [sc.aux_sym_3445]
  have h_step_5012 : (sc.T ^ 901)⁻¹ ≤ (sc.T ^ 900)⁻¹ / 3 := by
    rw [pow_succ, mul_inv, div_eq_mul_inv]
    exact mul_le_mul_of_nonneg_left (inv_anti₀ (by norm_num) (by linarith)) (by positivity)
  exact ⟨{
    k := k
    hk := h_step_4589
    cN := cN
    fld_1225 := h_step_55393
    fld_2414 := fun v => ⟨(hcb v).1, (hcb v).2.1⟩
    fld_2816 := fun v => (hcb v).2.2
    D := D
    hg := hg
    hR := hR
    err := g.β ^ 2 * sc.T ^ 30
    aux_sym_4207 := by positivity
    aux_sym_6813 := le_rfl
    fld_800 := hnz
    aux_sym_10750 := aux_sym_6672
    aux_sym_4155 := aux_sym_4448
    aux_sym_7458 := hfl
    sqrt_fld_2 := hsq
    neg := hneg
    number_field_log_fld_2 := by
      intro u hu h_step_3958 t aux_sym_799 ht Θ _ _ hΘ Z aux_sym_5944 κ hκ A₀ h_step_14430 hA
      obtain ⟨y, hy1, hy2, h_step_40754⟩ := alg_hom_dist_le_of_number_field_lem hI h3 u hu h_step_3958 aux_sym_799 ht Z aux_sym_5944 hΘ κ (hκ.trans h_step_5012) A₀ h_step_14430
        (fun γ hγ o o' h => congrArg (aux_sym_1850 (w.aux_decl_33 1)) (hA γ hγ o o' h))
      have hG : aux_sym_7877.aux_decl_973 t A₀ = integralAlgHomNnrealDef sc.n aux_sym_7877.b aux_sym_7877.j aux_sym_7877.τ A₀ t := rfl
      exact ⟨y, hy1, hy2, by
        rw [hG, show auxDef_5197 sc g = auxDef_4286 (g.β * sc.T ^ 2) sc.T from rfl]; linarith [h_step_1806]⟩
    fld_2706 := by
      intro t aux_sym_799 ht Θ _ _ hΘ Z aux_sym_5944 κ hκ A₀ h_step_14430 hA
      obtain ⟨y, hy1, hy2, h_step_40754⟩ := alg_hom_dist_le_of_exp_lem hI h3 aux_sym_799 ht Z aux_sym_5944 hΘ κ (hκ.trans h_step_5012) A₀ h_step_14430
        (fun γ hγ o o' h => congrArg (aux_sym_1850 (w.aux_decl_33 1)) (hA γ hγ o o' h))
      have hG : aux_sym_7877.aux_decl_973 t A₀ = integralAlgHomNnrealDef sc.n aux_sym_7877.b aux_sym_7877.j aux_sym_7877.τ A₀ t := rfl
      exact ⟨y, hy1, hy2, by
        rw [hG, show auxDef_5197 sc g = auxDef_4286 (g.β * sc.T ^ 2) sc.T from rfl]; linarith [h_step_1806]⟩
    number_field_log_fld := hfp
    fld_2814 := hfi
    mean := h_step_47938 }⟩

end aux_sym_9833.Field.AuxNs305
