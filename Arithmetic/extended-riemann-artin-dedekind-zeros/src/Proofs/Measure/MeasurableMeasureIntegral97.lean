module

public import Proofs.Measure.MeasureIntegrableInnerProdEq2

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1264


def aux_sym_257 (c b x : ℝ) : ℝ≥0∞ := if b ≤ x then ENNReal.ofReal (Real.exp c) else 0

def aux_sym_3831 (φ : ℝ → ℝ) (B : Finset ℝ) (x : ℝ) : ℝ≥0∞ := B.sup fun b => aux_sym_257 (φ b) b x

section aux_sym_3831
variable {φ : ℝ → ℝ}

private theorem aux_lem_11979 (c b : ℝ) :
    aux_sym_257 c b = (Ici b).indicator fun _ => ENNReal.ofReal (Real.exp c) := by
  ext x; simp [aux_sym_257, indicator_apply]

theorem measurable_lem_65 (c b : ℝ) : Measurable (aux_sym_257 c b) := by
  rw [aux_lem_11979]; exact measurable_const.indicator measurableSet_Ici

theorem integral_exp_eq_of_measure_lem (μ : Measure ℝ) (c b : ℝ) :
    ∫⁻ x, aux_sym_257 c b x ∂μ = ENNReal.ofReal (Real.exp c) * μ (Ici b) := by
  rw [aux_lem_11979, lintegral_indicator_const measurableSet_Ici]

theorem eq_of_finset_lem_47 (b : ℝ) (B : Finset ℝ) (x : ℝ) :
    aux_sym_3831 φ (insert b B) x = aux_sym_257 (φ b) b x ⊔ aux_sym_3831 φ B x :=
  Finset.sup_insert

theorem measurable_lem_25 (B : Finset ℝ) : Measurable (aux_sym_3831 φ B) :=
  Monotone.measurable fun _ _ h => Finset.sup_mono_fun fun b _ => by
    unfold aux_sym_257; split_ifs <;> first | exact le_rfl | exact zero_le | (exfalso; linarith)

theorem aux_le_lem_1352 (hφ : Monotone φ) (B : Finset ℝ) (x : ℝ) :
    aux_sym_3831 φ B x ≤ ENNReal.ofReal (Real.exp (φ x)) :=
  Finset.sup_le fun b _ => by
    unfold aux_sym_257; split_ifs with hb
    exacts [ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hφ hb)), zero_le]

theorem eq_of_finset_lem_49 (hφ : Monotone φ) {B : Finset ℝ} {b b' : ℝ} (hb' : b' ∈ B)
    (last : ∀ c ∈ B, c ≤ b') (hb : b' ≤ b) (x : ℝ) :
    aux_sym_257 (φ b) b x ⊓ aux_sym_3831 φ B x = aux_sym_257 (φ b') b x := by
  unfold aux_sym_257; split_ifs with hx
  · have hs : aux_sym_3831 φ B x = ENNReal.ofReal (Real.exp (φ b')) := le_antisymm
      (Finset.sup_le fun c hc => by
        rw [aux_sym_257, if_pos ((last c hc).trans (hb.trans hx))]; gcongr; exact hφ (last c hc))
      ((if_pos (hb.trans hx)).symm.trans_le (Finset.le_sup (f := fun c => aux_sym_257 (φ c) c x) hb'))
    rw [hs, inf_eq_right]; gcongr; exact hφ hb
  · exact inf_le_left.antisymm zero_le

theorem integral_exp_le_of_measure_lem (hφ : Continuous φ) (μ : Measure ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂μ ≤
      ⨆ t : Finset ℚ, ∫⁻ x, aux_sym_3831 φ (t.image (↑)) x ∂μ := by
  calc _ ≤ ∫⁻ x, ⨆ t : Finset ℚ, aux_sym_3831 φ (t.image (↑)) x ∂μ := lintegral_mono fun x => by
        obtain ⟨u, -, hu, lim⟩ := Real.exists_seq_rat_strictMono_tendsto x
        exact le_of_tendsto'
          (((ENNReal.continuous_ofReal.comp (Real.continuous_exp.comp hφ)).tendsto x).comp lim)
          fun n => le_iSup_of_le {u n} (by simp [aux_sym_3831, aux_sym_257, (hu n).le])
    _ = _ := lintegral_iSup_directed_of_measurable (fun _ => measurable_lem_25 _)
        (Monotone.directed_le fun _ _ h _ => Finset.sup_mono (Finset.image_subset_image h))

end aux_sym_3831

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : aux_sym_9784 E E}

def finset_aux_2 (ρ : AuxNs2179 r) (e : E) (φ : ℝ → ℝ) (B : Finset ℝ) : ρ.Sub Unit :=
  (B.sup fun b => ρ.aux_decl_365 e b ⟨0, φ b⟩) ⊔ ρ.K ⟨0, 0⟩

theorem eq_of_finset_lem_234 (ρ : AuxNs2179 r) (e : E) (φ : ℝ → ℝ) (b : ℝ) (B : Finset ℝ) :
    finset_aux_2 ρ e φ (insert b B) = ρ.aux_decl_365 e b ⟨0, φ b⟩ ⊔ finset_aux_2 ρ e φ B := by
  simp [finset_aux_2, sup_assoc]

theorem le_of_finset_lem_51 (ρ : AuxNs2179 r) (e : E) (φ : ℝ → ℝ) (B : Finset ℝ) :
    ρ.K ⟨0, 0⟩ ≤ finset_aux_2 ρ e φ B :=
  le_sup_right

theorem le_of_finset_lem_74 (ρ : AuxNs2179 r) (e : E) (φ : ℝ → ℝ) {b : ℝ} {B : Finset ℝ} (hb : b ∈ B) :
    ρ.aux_decl_365 e b ⟨0, φ b⟩ ≤ finset_aux_2 ρ e φ B :=
  le_sup_of_le_left (Finset.le_sup (f := fun b => ρ.aux_decl_365 e b ⟨0, φ b⟩) hb)

variable (h : AuxNs3507 r) {ρ : AuxNs2179 r} (W : AuxNs6111 ρ) {φ : ℝ → ℝ}
include h

theorem integral_eq_lem_30 (e : E) (b c : ℝ) :
    ρ.M.rel (ρ.aux_decl_365 e b ⟨0, c⟩) (ρ.K ⟨0, 0⟩) = ∫⁻ x, aux_sym_257 c b x ∂(aux_sym_217 h W e).aux_decl_3 := by
  rw [integral_exp_eq_of_measure_lem, h.exp_ennreal_lem_6, ← ennreal_eq_lem_8 h ρ, ← aux_eq_lem_7120 h W,
    measureReal_def, ENNReal.ofReal_toReal (measure_ne_top _ _)]

theorem eq_of_finset_lem_413 (hφ : Monotone φ) (e : E) {B : Finset ℝ} {b b' : ℝ} (hb' : b' ∈ B)
    (last : ∀ c ∈ B, c ≤ b') (hb : b' ≤ b) :
    ρ.aux_decl_365 e b ⟨0, φ b⟩ ⊓ finset_aux_2 ρ e φ B = ρ.aux_decl_365 e b ⟨0, φ b'⟩ :=
  le_antisymm ((h.aux_le_lem_8537 ρ e b _ _).trans' (inf_le_inf_left _ (sup_le (Finset.sup_le
    fun c hc => (aux_lem_25706 ρ e (hφ (last c hc)) le_rfl).trans (aux_le_lem_2530 ρ e c _))
      le_sup_right)))
    (le_inf (aux_lem_25706 ρ e (hφ hb) le_rfl)
      ((aux_lem_25706 ρ e le_rfl hb).trans (le_of_finset_lem_74 ρ e φ hb')))

theorem integral_eq_of_finset_lem_3 (hφ : Monotone φ) (e : E) (B : Finset ℝ) :
    ρ.M.rel (finset_aux_2 ρ e φ B) (ρ.K ⟨0, 0⟩) = ∫⁻ x, aux_sym_3831 φ B x ∂(aux_sym_217 h W e).aux_decl_3 := by
  induction B using Finset.induction_on_max with
  | empty => simp [finset_aux_2, aux_sym_3831, ρ.M.aux_eq_zero_lem_1373]
  | insert a s hlt ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · simpa [finset_aux_2, aux_sym_3831, ρ.M.aux_eq_lem_15046] using integral_eq_lem_30 h W e a (φ a)
    have aux_sym_3024 := aux_eq_lem_11512 (aux_le_lem_459 ρ e a ⟨0, φ a⟩) (le_of_finset_lem_51 ρ e φ s)
    have key := eq_of_finset_lem_49 hφ (s.max'_mem hs) (s.le_max' · ·) (hlt _ (s.max'_mem hs)).le
    rw [eq_of_finset_lem_413 h hφ e (s.max'_mem hs) (s.le_max' · ·) (hlt _ (s.max'_mem hs)).le,
      ← eq_of_finset_lem_234, integral_eq_lem_30 h W, integral_eq_lem_30 h W, ih] at aux_sym_3024
    refine (ENNReal.add_left_inj ?_).1 (aux_sym_3024.trans ?_)
    · rw [← integral_eq_lem_30 h W]; exact aux_ne_lem_20 h ρ e a _
    rw [← lintegral_add_left (measurable_lem_65 _ _), ← lintegral_add_left (measurable_lem_25 _)]
    exact lintegral_congr fun x => by
      rw [eq_of_finset_lem_47, ← key]; exact (min_add_max _ _).symm.trans (add_comm _ _)

theorem integral_exp_eq_of_continuous_lem (hφ : Monotone φ) (hφ' : Continuous φ) (e : E) {T : ρ.Sub Unit}
    (hK : ρ.K ⟨0, 0⟩ ≤ T) (below : ∀ b, ρ.aux_decl_365 e b ⟨0, φ b⟩ ≤ T)
    (span : ∀ ε > (0 : ℝ≥0∞), ∃ B, ρ.M.rel T (finset_aux_2 ρ e φ B) ≤ ε) :
    ρ.M.rel T (ρ.K ⟨0, 0⟩) = ∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂(aux_sym_217 h W e).aux_decl_3 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_)
    ((integral_exp_le_of_measure_lem hφ' _).trans (iSup_le fun t => ?_))
  · obtain ⟨B, hB⟩ := span ε (ENNReal.coe_pos.2 hε)
    rw [add_comm]
    exact (ρ.M.aux_le_lem_7259 _ _ _).trans (add_le_add hB
      ((integral_eq_of_finset_lem_3 h W hφ e B).trans_le (lintegral_mono (aux_le_lem_1352 hφ B))))
  · rw [← integral_eq_of_finset_lem_3 h W hφ]
    exact ρ.M.aux_le_lem_5168 (sup_le (Finset.sup_le fun b _ => below b) hK) _

theorem integral_norm_lem (e : E) :
    ∫⁻ x, ENNReal.ofReal (Real.exp x) ∂(aux_sym_217 h W e).aux_decl_3 =
      ENNReal.ofReal (Real.exp (‖e‖ ^ 2 / 2)) := by
  simpa [norm_exp_lem_3 h] using (integral_exp_eq_of_continuous_lem h W (φ := fun x => 0 + x) (monotone_id.const_add 0)
    (by fun_prop) e le_sup_right (fun b => aux_le_lem_7357 ρ e b 0) fun ε hε => by
      obtain ⟨B, hB⟩ := h.finset_le_of_ennreal_nnreal_lem_4 ρ e 0 hε
      exact ⟨B, (ρ.M.aux_le_lem_5168 (sup_le_sup_left (le_of_finset_lem_51 ρ e _ B) _) _).trans
        ((ρ.M.aux_eq_lem_15046 _ _).trans_le hB)⟩).symm

theorem le_of_ennreal_nnreal_lem_9 (e : E) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ b, ρ.M.rel (ρ.U ⟨0, c⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.aux_decl_365 e b ⟨0, c⟩) ≤ ε := by
  obtain ⟨δ, -, hδ, h_step_25730⟩ := ENNReal.lt_iff_exists_real_btwn.1 hε
  obtain ⟨b, hb⟩ : ∃ b, b = Real.log δ - c - ‖e‖ ^ 2 / 2 := ⟨_, rfl⟩
  refine ⟨b, ((ENNReal.le_sub_of_add_le_right (aux_ne_lem_20 h ρ e b c)
    (ρ.M.rel_add (aux_le_lem_459 ρ e b _) (aux_le_lem_2530 ρ e b c)).ge).trans (le_trans ?_ h_step_25730.le))⟩
  have key : Real.exp c * (Real.exp (‖e‖ ^ 2 / 2) * Real.exp b) = δ := by
    rw [← Real.exp_add, ← Real.exp_add, hb]; ring_nf; exact Real.exp_log (ENNReal.ofReal_pos.1 hδ)
  rw [norm_exp_lem_3 h, h.exp_ennreal_lem_6, ← ennreal_eq_lem_8 h ρ, ← ENNReal.ofReal_mul (Real.exp_pos c).le,
    ← ENNReal.ofReal_sub _ (mul_nonneg (Real.exp_pos c).le (aux_le_lem_5532 ρ e b))]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_div, add_zero]
  exact ENNReal.ofReal_le_ofReal (by nlinarith [norm_exp_le_lem_39 h ρ e b, Real.exp_pos c])

theorem integral_exp_lem_2 (ξ : E) (β β' : ℝ) : ρ.M.rel (ρ.U ⟨ξ, β⟩ ⊔ ρ.U ⟨0, β'⟩) (ρ.K ⟨0, 0⟩) =
    ∫⁻ x, ENNReal.ofReal (Real.exp (max (x + β) β')) ∂(aux_sym_217 h W ξ).aux_decl_3 := by
  rw [← ρ.M.aux_eq_lem_15046]
  refine integral_exp_eq_of_continuous_lem h W (φ := fun x => max (x + β) β')
    (fun a b hab => max_le_max_right β' (add_le_add_left hab β)) (by fun_prop) ξ le_sup_right
    (fun b => ?_) fun ε hε => ?_
  · rcases le_total (b + β) β' with hb | hb
    · rw [max_eq_right hb]
      exact (aux_le_lem_2530 ρ ξ b β').trans (sup_le_sup_right le_sup_right _)
    · rw [max_eq_left hb, add_comm]
      exact (aux_le_lem_7357 ρ ξ b β).trans (sup_le_sup_right le_sup_left _)
  obtain ⟨B, hB⟩ := h.finset_le_of_ennreal_nnreal_lem_4 ρ ξ β (ENNReal.half_pos hε.ne')
  obtain ⟨b₀, hb₀⟩ := le_of_ennreal_nnreal_lem_9 h (ρ := ρ) ξ β' (ENNReal.half_pos hε.ne')
  refine ⟨insert b₀ B, ?_⟩
  rw [sup_assoc, ← ENNReal.add_halves ε]
  refine (aux_le_lem_7190 _ _ _).trans (add_le_add ((ρ.M.aux_le_lem_9646 _ (sup_le
    (Finset.sup_le fun b hb => ?_) (le_of_finset_lem_51 ρ ξ _ _))).trans hB)
    ((ρ.M.aux_le_lem_9646 _ ?_).trans hb₀))
  · exact (aux_lem_25706 ρ ξ (le_max_of_le_left (add_comm β b).le) le_rfl).trans
      (le_of_finset_lem_74 ρ ξ (fun x => max (x + β) β') (Finset.mem_insert_of_mem hb))
  · exact (aux_lem_25706 ρ ξ (le_max_right _ _) le_rfl).trans
      (le_of_finset_lem_74 ρ ξ (fun x => max (x + β) β') (Finset.mem_insert_self _ _))

end aux_sym_4249.AuxNs65.AuxNs1264
