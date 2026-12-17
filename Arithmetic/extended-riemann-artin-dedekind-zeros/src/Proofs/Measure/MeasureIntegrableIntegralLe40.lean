module

public import Proofs.Finset.ExpLogFinsetLe21

@[expose] public section

open Finset MeasureTheory
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs4959
variable {ρ κ : Type} [Fintype ρ] [Fintype κ] {I : Finset auxDef_9505} {E : Finset ℝ} {j n : ℕ}
  {s : aux_sym_10109 auxDef_9505 ρ κ} {τ : finsetDef_450 E → κ ⊕ ρ → ℕ}

theorem aux_le_lem_4750 {Y Y' : aux_sym_384 auxDef_9505} (h : Y ≤ Y') : aux_sym_9555 Y' I j ≤ aux_sym_9555 Y I j := by
  cases isEmpty_or_nonempty (aux_sym_8238 I j)
  · simp [aux_sym_9555]
  unfold aux_sym_9555
  have hf : (aux_sym_8238.aux_sym_5829 Y' : aux_sym_8238 I j → AuxNs1832 I j).FactorsThrough (aux_sym_8238.aux_sym_5829 Y) :=
    fun _ _ => aux_sym_8238.aux_eq_lem_10574 h
  refine Real.log_le_log (Nat.cast_pos.2 (card_pos.2 (univ_nonempty.image _))) (Nat.cast_le.2 ?_)
  refine card_le_card_of_surjOn (Function.extend (aux_sym_8238.aux_sym_5829 Y) (aux_sym_8238.aux_sym_5829 Y') id) fun _ hb => ?_
  obtain ⟨ω, -, rfl⟩ := mem_image.1 hb
  exact ⟨_, mem_image_of_mem _ (mem_univ ω), hf.extend_apply id ω⟩

theorem integrable_lem_43 {x : aux_sym_1917 auxDef_9505} (hx : x.AuxNs6217 I) (j : ℕ) :
    IntegrableOn (fun t => aux_sym_9555 (x t) I j) (Set.Ioi 0) := by
  obtain ⟨t₀, ht₀⟩ := hx.high
  have hanti : Antitone fun t => aux_sym_9555 (x t) I j := fun _ _ h => aux_le_lem_4750 (hx.mono h)
  refine ((hanti.antitoneOn _).integrableOn_isCompact (isCompact_Icc (a := 0) (b := t₀)))
    |>.of_forall_sdiff_eq_zero measurableSet_Ioi fun t ht => ?_
  rw [top_unique (ht₀.symm.le.trans (hx.mono (not_le.1 fun h => ht.2 ⟨le_of_lt ht.1, h⟩).le)),
    aux_eq_zero_lem_1922]

theorem aux_eq_lem_7180 (x : aux_sym_1917 auxDef_9505) (I : Finset auxDef_9505) (j : ℕ) :
    integralFinsetDef_2 x I j = (∫ t in Set.Ioi (0 : ℝ), aux_sym_9555 (x (t * (aux_sym_197 j)⁻¹)) I j) / 2 := by
  have h := integral_comp_mul_right_Ioi (fun t => aux_sym_9555 (x t) I j) 0 (inv_pos.2 (aux_sym_6118 j))
  simp only [zero_mul, inv_inv, smul_eq_mul] at h
  rw [h, integralFinsetDef_2]
  ring

theorem log_card_le_lem_3 (hx : ∀ c, (s.x c).AuxNs6217 I) {M : ℝ} (aux_sym_7333 : 0 ≤ M) (hM : ∀ e ∈ E, e ≤ M)
    (hn : 0 < n) (h : aux_sym_1848 s I E j n τ ≠ 0) :
    integralISupDef (aux_sym_1848 s I E j n τ) (fun e : E => e * aux_sym_197 j) ≤
      ∑ c, auxDef_4518 τ c * integralFinsetDef_2 (s.x c) I j + M * Real.log (Fintype.card κ) * n := by
  have hw := aux_sym_6118 j
  have hL : 0 ≤ (n : ℝ) * Real.log (Fintype.card κ) :=
    mul_nonneg n.cast_nonneg (Real.log_natCast_nonneg _)
  obtain ⟨A, hA⟩ : ∃ A : ℝ → ℝ,
      A = (Set.Ioc 0 (M * aux_sym_197 j)).indicator fun _ => n * Real.log (Fintype.card κ) := ⟨_, rfl⟩
  obtain ⟨B, hB⟩ : ∃ B : κ → ℝ → ℝ,
      B = fun c t => auxDef_4518 τ c * aux_sym_9555 (s.x c (t * (aux_sym_197 j)⁻¹)) I j := ⟨_, rfl⟩
  have hBi (c : κ) : IntegrableOn (B c) (Set.Ioi 0) := by
    subst hB
    exact ((integrableOn_Ioi_comp_mul_right_iff (fun t => aux_sym_9555 (s.x c t) I j) 0
      (inv_pos.2 hw)).2 (by simpa using integrable_lem_43 (hx c) j)).const_mul _
  have h_step_51209 : IntegrableOn A (Set.Ioi 0) := by
    subst hA
    exact ((integrableOn_const (μ := volume) (s := Set.Ioc 0 (M * aux_sym_197 j))
      measure_Ioc_lt_top.ne).integrable_indicator measurableSet_Ioc).integrableOn
  have hR (t : ℝ) : 0 ≤ A t + ∑ c, B c t := by
    subst hA hB
    exact add_nonneg (Set.indicator_nonneg (fun _ _ => hL) _)
      (sum_nonneg fun c _ => mul_nonneg (Nat.cast_nonneg _) (Real.log_natCast_nonneg _))
  have hS := integrable_finsetSum univ fun c _ => hBi c
  have key : integralISupDef (aux_sym_1848 s I E j n τ) (fun e : E => e * aux_sym_197 j) * 2 ≤
      ∫ t in Set.Ioi 0, (A t + ∑ c, B c t) := by
    rw [integralISupDef, div_mul_cancel₀ _ two_ne_zero]
    refine integral_mono_of_nonneg (ae_of_all _ fun t => Real.iSup_nonneg fun e => ?_) (h_step_51209.add hS)
      (ae_restrict_of_forall_mem measurableSet_Ioi fun t ht => Real.iSup_le (fun e => ?_) (hR t))
    · split_ifs
      exacts [aux_le_lem_8496 _ _, le_rfl]
    · split_ifs with hte
      · have h_step_10175 : t * (aux_sym_197 j)⁻¹ ≤ e := by
          simpa [hw.ne'] using mul_le_mul_of_nonneg_right hte (inv_nonneg.2 hw.le)
        subst hA hB
        dsimp only
        rw [Set.indicator_of_mem (show t ∈ Set.Ioc 0 (M * aux_sym_197 j) from
          ⟨ht, hte.trans (mul_le_mul_of_nonneg_right (hM e e.2) hw.le)⟩)]
        exact (log_card_le_lem_14 hn h e).trans (add_le_add le_rfl (sum_le_sum fun c _ =>
          mul_le_mul_of_nonneg_left (aux_le_lem_4750 ((hx c).mono h_step_10175)) (Nat.cast_nonneg _)))
      · exact hR t
  have hAint : ∫ t in Set.Ioi 0, A t = M * aux_sym_197 j * (n * Real.log (Fintype.card κ)) := by
    rw [hA, setIntegral_indicator measurableSet_Ioc, Set.inter_eq_right.2 Set.Ioc_subset_Ioi_self,
      setIntegral_const, Real.volume_real_Ioc_of_le (mul_nonneg aux_sym_7333 hw.le), smul_eq_mul, sub_zero]
  have hBint (c : κ) : ∫ t in Set.Ioi 0, B c t = 2 * (auxDef_4518 τ c * integralFinsetDef_2 (s.x c) I j) := by
    subst hB
    rw [integral_const_mul, aux_eq_lem_7180]
    ring
  rw [integral_add h_step_51209 hS, integral_finsetSum univ fun c _ => hBi c] at key
  simp only [hAint, hBint, ← mul_sum] at key
  nlinarith [aux_sym_5122 j, mul_nonneg aux_sym_7333 hL]

end aux_sym_4249.AuxNs65.AuxNs4959
