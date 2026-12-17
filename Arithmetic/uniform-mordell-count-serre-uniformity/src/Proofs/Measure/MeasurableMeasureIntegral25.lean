module

public import Proofs.Measure.MeasureIntegrableInnerProdEq

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1264

def aux_sym_257 (c b x : ℝ) : ℝ≥0∞ := if b ≤ x then ENNReal.ofReal (Real.exp c) else 0

def aux_sym_3831 (φ : ℝ → ℝ) (B : Finset ℝ) (x : ℝ) : ℝ≥0∞ := B.sup fun b => aux_sym_257 (φ b) b x

section aux_sym_3831
variable {φ : ℝ → ℝ}

theorem measurable_lem_65 (c b : ℝ) : Measurable (aux_sym_257 c b) :=
  Measurable.ite measurableSet_Ici measurable_const measurable_const

theorem integral_exp_eq_of_measure_lem (μ : Measure ℝ) (c b : ℝ) :
    ∫⁻ x, aux_sym_257 c b x ∂μ = ENNReal.ofReal (Real.exp c) * μ (Ici b) := by
  rw [← lintegral_indicator_const measurableSet_Ici]
  rfl

theorem eq_of_finset_lem_47 (b : ℝ) (B : Finset ℝ) (x : ℝ) : aux_sym_3831 φ (insert b B) x = aux_sym_257 (φ b) b x ⊔ aux_sym_3831 φ B x :=
  Finset.sup_insert

theorem measurable_lem_25 (B : Finset ℝ) : Measurable (aux_sym_3831 φ B) := by
  induction B using Finset.induction_on with
  | empty => exact measurable_const
  | insert b B _ ih => exact funext (eq_of_finset_lem_47 b B) ▸ (measurable_lem_65 _ _).sup ih

theorem aux_le_lem_1352 (hφ : Monotone φ) (B : Finset ℝ) (x : ℝ) : aux_sym_3831 φ B x ≤ ENNReal.ofReal (Real.exp (φ x)) :=
  Finset.sup_le fun b _ => by
    unfold aux_sym_257
    split_ifs with hb
    · exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hφ hb))
    · exact zero_le

theorem eq_of_finset_lem_49 (hφ : Monotone φ) {B : Finset ℝ} {b b' : ℝ} (hb' : b' ∈ B) (last : ∀ c ∈ B, c ≤ b')
    (hb : b' ≤ b) (x : ℝ) : aux_sym_257 (φ b) b x ⊓ aux_sym_3831 φ B x = aux_sym_257 (φ b') b x := by
  by_cases hx : b ≤ x
  · have top : aux_sym_3831 φ B x = ENNReal.ofReal (Real.exp (φ b')) := by
      refine le_antisymm (Finset.sup_le fun c hc => ?_) (Finset.le_sup_of_le hb' (ite_eq_left (hb.trans hx)).ge)
      rw [aux_sym_257, ite_eq_left (((last c hc).trans hb).trans hx)]
      exact ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hφ (last c hc)))
    rw [top, aux_sym_257, aux_sym_257, ite_eq_left hx, ite_eq_left hx,
      inf_eq_right.2 (ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (hφ hb)))]
  · simp [aux_sym_257, hx]

theorem integral_exp_le_of_measure_lem (hφ : Continuous φ) (μ : Measure ℝ) :
    ∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂μ ≤ ⨆ t : Finset ℚ, ∫⁻ x, aux_sym_3831 φ (t.image (↑)) x ∂μ := by
  have mono : Monotone fun t : Finset ℚ => aux_sym_3831 φ (t.image (↑)) :=
    fun _ _ hst _ => Finset.sup_mono (Finset.image_subset_image hst)
  rw [← lintegral_iSup_directed_of_measurable (fun _ => measurable_lem_25 _) mono.directed_le]
  refine lintegral_mono fun x => ?_
  obtain ⟨u, -, lt, lim⟩ := Real.exists_seq_rat_strictMono_tendsto x
  have cont : Continuous fun y => ENNReal.ofReal (Real.exp (φ y)) := ENNReal.continuous_ofReal.comp (by fun_prop)
  refine le_of_tendsto' ((cont.tendsto x).comp lim) fun n => le_iSup_of_le {u n} ?_
  simp [aux_sym_3831, aux_sym_257, (lt n).le]

end aux_sym_3831

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : aux_sym_9784 E E}

def finset_aux_2 (ρ : AuxNs2179 r) (e : E) (φ : ℝ → ℝ) (B : Finset ℝ) : ρ.Sub Unit :=
  (B.sup fun b => ρ.aux_decl_365 e b ⟨0, φ b⟩) ⊔ ρ.K ⟨0, 0⟩

theorem eq_of_finset_lem_234 (ρ : AuxNs2179 r) (e : E) (φ : ℝ → ℝ) (b : ℝ) (B : Finset ℝ) :
    finset_aux_2 ρ e φ (insert b B) = ρ.aux_decl_365 e b ⟨0, φ b⟩ ⊔ finset_aux_2 ρ e φ B := by
  rw [finset_aux_2, Finset.sup_insert, sup_assoc, finset_aux_2]

theorem le_of_finset_lem_51 (ρ : AuxNs2179 r) (e : E) (φ : ℝ → ℝ) (B : Finset ℝ) : ρ.K ⟨0, 0⟩ ≤ finset_aux_2 ρ e φ B := le_sup_right

theorem le_of_finset_lem_74 (ρ : AuxNs2179 r) (e : E) (φ : ℝ → ℝ) {b : ℝ} {B : Finset ℝ} (hb : b ∈ B) :
    ρ.aux_decl_365 e b ⟨0, φ b⟩ ≤ finset_aux_2 ρ e φ B :=
  le_sup_of_le_left (Finset.le_sup (f := fun b => ρ.aux_decl_365 e b ⟨0, φ b⟩) hb)

variable (h : AuxNs3507 r) {ρ : AuxNs2179 r} (W : AuxNs6111 ρ) {φ : ℝ → ℝ}
include h

theorem integral_eq_lem_30 (e : E) (b c : ℝ) :
    ρ.M.rel (ρ.aux_decl_365 e b ⟨0, c⟩) (ρ.K ⟨0, 0⟩) = ∫⁻ x, aux_sym_257 c b x ∂(aux_sym_217 h W e).aux_decl_3 := by
  rw [integral_exp_eq_of_measure_lem, h.exp_ennreal_lem_6, ← ennreal_eq_lem_8 h, ← aux_eq_lem_7120 h W, ofReal_measureReal]

theorem eq_of_finset_lem_413 (hφ : Monotone φ) (e : E) {B : Finset ℝ} {b b' : ℝ} (hb' : b' ∈ B) (last : ∀ c ∈ B, c ≤ b')
    (hb : b' ≤ b) : ρ.aux_decl_365 e b ⟨0, φ b⟩ ⊓ finset_aux_2 ρ e φ B = ρ.aux_decl_365 e b ⟨0, φ b'⟩ := by
  refine le_antisymm (le_trans (inf_le_inf_left _ ?_) (h.aux_le_lem_8537 ρ e b _ ⟨0, φ b'⟩))
    (le_inf (aux_lem_25706 ρ e (hφ hb) le_rfl) ((aux_lem_25706 ρ e le_rfl hb).trans (le_of_finset_lem_74 ρ e φ hb')))
  refine sup_le (Finset.sup_le fun c hc => (aux_lem_25706 ρ e (hφ (last c hc)) le_rfl).trans ?_) le_sup_right
  exact aux_le_lem_2530 ρ e c _

theorem integral_eq_of_finset_lem_3 (hφ : Monotone φ) (e : E) (B : Finset ℝ) :
    ρ.M.rel (finset_aux_2 ρ e φ B) (ρ.K ⟨0, 0⟩) = ∫⁻ x, aux_sym_3831 φ B x ∂(aux_sym_217 h W e).aux_decl_3 := by
  induction B using Finset.induction_on_max with
  | empty => simp [finset_aux_2, aux_sym_3831, ρ.M.aux_eq_zero_lem_1373]
  | insert b B hB ih =>
    rcases B.eq_empty_or_nonempty with rfl | ne
    · simp [finset_aux_2, aux_sym_3831, ρ.M.aux_eq_lem_15046, integral_eq_lem_30 h W]
    have hb' := B.max'_mem ne
    have aux_sym_8350 := aux_eq_lem_11512 (aux_le_lem_459 ρ e b ⟨0, φ b⟩) (le_of_finset_lem_51 ρ e φ B)
    rw [← eq_of_finset_lem_234, eq_of_finset_lem_413 h hφ e hb' B.le_max' (hB _ hb').le, ih, integral_eq_lem_30 h W e b (φ b),
      ← lintegral_add_left (measurable_lem_65 _ _)] at aux_sym_8350
    refine (ENNReal.add_left_inj (aux_ne_lem_20 h ρ e b (φ (B.max' ne)))).1 (aux_sym_8350.trans ?_)
    rw [integral_eq_lem_30 h W, ← lintegral_add_left (measurable_lem_25 _)]
    refine lintegral_congr fun x => ?_
    rw [eq_of_finset_lem_47, ← eq_of_finset_lem_49 hφ hb' B.le_max' (hB _ hb').le, max_add_min]

theorem integral_exp_eq_of_continuous_lem (hφ : Monotone φ) (hφ' : Continuous φ) (e : E) {T : ρ.Sub Unit} (hK : ρ.K ⟨0, 0⟩ ≤ T)
    (below : ∀ b, ρ.aux_decl_365 e b ⟨0, φ b⟩ ≤ T) (span : ∀ ε > (0 : ℝ≥0∞), ∃ B, ρ.M.rel T (finset_aux_2 ρ e φ B) ≤ ε) :
    ρ.M.rel T (ρ.K ⟨0, 0⟩) = ∫⁻ x, ENNReal.ofReal (Real.exp (φ x)) ∂(aux_sym_217 h W e).aux_decl_3 := by
  refine le_antisymm (ENNReal.le_of_forall_pos_le_add fun ε hε _ => ?_) ?_
  · obtain ⟨B, hB⟩ := span ε (by exact_mod_cast hε)
    refine (ρ.M.aux_le_lem_7259 T (finset_aux_2 ρ e φ B) _).trans ?_
    rw [add_comm, integral_eq_of_finset_lem_3 h W hφ]
    exact add_le_add (lintegral_mono (aux_le_lem_1352 hφ B)) hB
  · refine (integral_exp_le_of_measure_lem hφ' _).trans (iSup_le fun t => ?_)
    rw [← integral_eq_of_finset_lem_3 h W hφ]
    exact ρ.M.aux_le_lem_5168 (sup_le (Finset.sup_le fun b _ => below b) hK) _

theorem integral_norm_lem (e : E) :
    ∫⁻ x, ENNReal.ofReal (Real.exp x) ∂(aux_sym_217 h W e).aux_decl_3 = ENNReal.ofReal (Real.exp (‖e‖ ^ 2 / 2)) := by
  have := integral_exp_eq_of_continuous_lem h W (φ := fun b => 0 + b) (fun _ _ hb => by simpa using hb) (by fun_prop) e
    le_sup_right (fun b => aux_le_lem_7357 ρ e b 0) fun ε hε => by
      obtain ⟨B, hB⟩ := h.finset_le_of_ennreal_nnreal_lem_4 ρ e 0 hε
      refine ⟨B, le_trans ?_ hB⟩
      simpa only [finset_aux_2, sup_assoc, sup_idem] using
        ρ.M.aux_le_lem_7067 (ρ.U ⟨e, 0⟩) (finset_aux_2 ρ e (fun b => 0 + b) B) (ρ.K ⟨0, 0⟩)
  simpa only [norm_exp_lem_3 h, zero_add] using this.symm

theorem le_of_ennreal_nnreal_lem_9 (e : E) (c : ℝ) {ε : ℝ≥0∞} (hε : 0 < ε) :
    ∃ b, ρ.M.rel (ρ.U ⟨0, c⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.aux_decl_365 e b ⟨0, c⟩) ≤ ε := by
  have lim : Tendsto (fun b => ENNReal.ofReal (Real.exp c * (Real.exp (‖e‖ ^ 2 / 2) * Real.exp b))) atBot (𝓝 0) := by
    simpa using ENNReal.tendsto_ofReal
      ((Real.tendsto_exp_atBot.const_mul (Real.exp (‖e‖ ^ 2 / 2))).const_mul (Real.exp c))
  obtain ⟨b, hb⟩ := (lim.eventually (ge_mem_nhds hε)).exists
  refine ⟨b, le_trans ?_ hb⟩
  have add := ρ.M.rel_add (aux_le_lem_459 ρ e b ⟨0, c⟩) (aux_le_lem_2530 ρ e b c)
  rw [norm_exp_lem_3 h, h.exp_ennreal_lem_6, ← ennreal_eq_lem_8 h, ← ENNReal.ofReal_mul (Real.exp_pos c).le] at add
  rw [ENNReal.eq_sub_of_add_eq ENNReal.ofReal_ne_top add.symm,
    ← ENNReal.ofReal_sub _ (mul_nonneg (Real.exp_pos c).le (aux_le_lem_5532 ρ e b))]
  refine ENNReal.ofReal_le_ofReal ?_
  have := mul_le_mul_of_nonneg_left (norm_exp_le_lem_39 h ρ e b) (Real.exp_pos c).le
  simpa [mul_sub] using this

theorem integral_exp_lem_2 (ξ : E) (β β' : ℝ) : ρ.M.rel (ρ.U ⟨ξ, β⟩ ⊔ ρ.U ⟨0, β'⟩) (ρ.K ⟨0, 0⟩) =
    ∫⁻ x, ENNReal.ofReal (Real.exp (max (x + β) β')) ∂(aux_sym_217 h W ξ).aux_decl_3 := by
  rw [← ρ.M.aux_eq_lem_15046]
  refine integral_exp_eq_of_continuous_lem h W (φ := fun x => max (x + β) β')
    (fun _ _ hb => max_le_max_right _ (by simpa using hb)) (by fun_prop) ξ le_sup_right (fun b => ?_) fun ε hε => ?_
  · rcases le_total (b + β) β' with hb | hb
    · rw [max_eq_right hb]
      exact (aux_le_lem_2530 ρ ξ b β').trans (sup_le_sup_right le_sup_right _)
    · rw [max_eq_left hb, add_comm]
      exact (aux_le_lem_7357 ρ ξ b β).trans (sup_le_sup_right le_sup_left _)
  obtain ⟨B, hB⟩ := h.finset_le_of_ennreal_nnreal_lem_4 ρ ξ β (ENNReal.half_pos hε.ne')
  obtain ⟨b, hb⟩ := le_of_ennreal_nnreal_lem_9 h (ρ := ρ) ξ β' (ENNReal.half_pos hε.ne')
  refine ⟨insert b B, ?_⟩
  set φ : ℝ → ℝ := fun x => max (x + β) β'
  have h₁ : ρ.M.rel (ρ.U ⟨ξ, β⟩) (finset_aux_2 ρ ξ φ (insert b B)) ≤ ε / 2 := by
    refine (ρ.M.aux_le_lem_9646 _ (sup_le (Finset.sup_le fun c hc => ?_) (le_of_finset_lem_51 ρ ξ φ _))).trans hB
    exact (aux_lem_25706 ρ ξ ((add_comm β c).trans_le (le_max_left _ _)) le_rfl).trans
      (le_of_finset_lem_74 ρ ξ φ (Finset.mem_insert_of_mem hc))
  have h₂ : ρ.M.rel (ρ.U ⟨0, β'⟩ ⊔ ρ.K ⟨0, 0⟩) (finset_aux_2 ρ ξ φ (insert b B)) ≤ ε / 2 :=
    (ρ.M.aux_le_lem_9646 _ ((aux_lem_25706 ρ ξ (le_max_right _ _) le_rfl).trans
      (le_of_finset_lem_74 ρ ξ φ (Finset.mem_insert_self b B)))).trans hb
  rw [sup_assoc, ← ENNReal.add_halves ε]
  exact (aux_le_lem_7190 _ _ _).trans (add_le_add h₁ h₂)

end aux_sym_4249.AuxNs65.AuxNs1264
