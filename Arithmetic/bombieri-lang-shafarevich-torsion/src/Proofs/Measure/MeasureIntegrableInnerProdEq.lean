module

public import Proofs.Matrix.MatrixInnerProdTendsto
public import Proofs.General.AuxModule21
public import Proofs.General.AuxLeLemmas25
public import Proofs.Measure.MeasureFilterEnnrealLe

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal
noncomputable section
namespace aux_sym_4249.AuxNs65.AuxNs1264

section len
variable {M : AuxStruct328.{0} ℚ}

theorem aux_eq_lem_11512 {A B K : M.toAuxStruct26.Sub Unit} (hA : K ≤ A) (hB : K ≤ B) :
    M.rel (A ⊔ B) K + M.rel (A ⊓ B) K = M.rel A K + M.rel B K := by
  rw [M.rel_add hB le_sup_right, M.rel_add (le_inf hA hB) (inf_le_left : A ⊓ B ≤ A), M.aux_eq_lem_15046, M.fld_2898]
  ring

theorem aux_le_lem_7190 (A B S : M.toAuxStruct26.Sub Unit) : M.rel (A ⊔ B) S ≤ M.rel A S + M.rel B S := by
  refine (M.aux_le_lem_7259 _ (S ⊔ B) _).trans (add_le_add (M.aux_le_lem_7067 A S B) ?_)
  rw [M.aux_eq_lem_3497]

variable {A B S T : M.toAuxStruct26.Sub Unit} (W : AuxNs218 M A B)

theorem aux_sym_7505 (hS : B ≤ S) (hS' : S ≤ A) (hT : B ≤ T) (hT' : T ≤ A) :
    W.N.rel (W.read Unit S) (W.read Unit T) = M.rel S T :=
  W.aux_sym_7505 Unit S T (by rwa [AuxStruct26.Sub.aux_eq_lem_16223]) (by rwa [AuxStruct26.Sub.aux_eq_lem_16223]) (by rwa [AuxStruct26.Sub.aux_eq_lem_16223])
    (by rwa [AuxStruct26.Sub.aux_eq_lem_16223])

theorem aux_sym_7258 (hS : B ≤ S) (hS' : S ≤ A) (hT : B ≤ T) (hT' : T ≤ A) :
    W.read Unit (S ⊓ T) = W.read Unit S ⊓ W.read Unit T :=
  W.aux_sym_7258 Unit S T (by rwa [AuxStruct26.Sub.aux_eq_lem_16223]) (by rwa [AuxStruct26.Sub.aux_eq_lem_16223]) (by rwa [AuxStruct26.Sub.aux_eq_lem_16223])
    (by rwa [AuxStruct26.Sub.aux_eq_lem_16223])

theorem aux_eq_lem_519 (hS : B ≤ S) (hS' : S ≤ A) : val (W.read Unit S) = (M.rel S B).toReal := by
  have bot : W.read Unit B = ⊥ := by simpa only [AuxStruct26.Sub.aux_eq_lem_16223] using W.fld_2356 Unit
  rw [aux_sym_3844.aux_eq_lem_4150, aux_sym_3844.aux_sym_6360, ← bot, aux_sym_7505 W hS hS' le_rfl (hS.trans hS')]

theorem aux_eq_lem_6466 (h : B ≤ A) : aux_sym_127 (W.N.Sub Unit) = (M.rel A B).toReal := by
  have top : W.read Unit A = ⊤ := by simpa only [AuxStruct26.Sub.aux_eq_lem_16223] using W.fld_1802 Unit
  rw [aux_sym_127, ← top, aux_eq_lem_519 W h le_rfl]

theorem aux_le_lem_1544 (hS : B ≤ S) (hS' : S ≤ A) (hT : B ≤ T) (hT' : T ≤ A)
    (h : W.read Unit S ≤ W.read Unit T) : S ≤ T :=
  M.strict (by rw [← aux_sym_7505 W hS hS' hT hT', W.N.aux_sym_7315 h])

end len

variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E] {r : aux_sym_9784 E E}

section order
variable (ρ : AuxNs2179 r)

theorem aux_le_lem_459 (e : E) (b : ℝ) (a : Tag E) : ρ.K ⟨0, 0⟩ ≤ ρ.aux_decl_365 e b a :=
  (ρ.aux_eq_lem_1104 _ _ _ _).2 (by rintro _ ⟨y, -, rfl⟩; exact le_sup_right)

theorem aux_le_lem_5347 (e : E) (b c : ℝ) {y : ℝ} (hy : 0 ≤ y) :
    ρ.aux_decl_365 e b ⟨0, c⟩ ≤ ρ.U ⟨y • e, c - y * b⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  simpa [aux_sym_7026] using (ρ.aux_eq_lem_1104 ⟨0, 0⟩ (aux_sym_7026 0 e) c b).1 ⟨y, hy, rfl⟩

theorem aux_le_lem_2530 (e : E) (b c : ℝ) : ρ.aux_decl_365 e b ⟨0, c⟩ ≤ ρ.U ⟨0, c⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  simpa using aux_le_lem_5347 ρ e b c le_rfl

theorem aux_le_lem_7357 (e : E) (b c : ℝ) : ρ.aux_decl_365 e b ⟨0, c + b⟩ ≤ ρ.U ⟨e, c⟩ ⊔ ρ.K ⟨0, 0⟩ := by
  simpa using aux_le_lem_5347 ρ e b (c + b) zero_le_one

theorem aux_lem_25706 (e : E) {b b' c c' : ℝ} (hc : c ≤ c') (hb : b' ≤ b) : ρ.aux_decl_365 e b ⟨0, c⟩ ≤ ρ.aux_decl_365 e b' ⟨0, c'⟩ :=
  ρ.aux_sym_3433 _ _ hc hb

theorem aux_eq_lem_685 (e : E) {y : ℝ} (hy : 0 < y) (b c : ℝ) : ρ.aux_decl_365 (y • e) (y * b) ⟨0, c⟩ = ρ.aux_decl_365 e b ⟨0, c⟩ := by
  refine (ρ.aux_eq_lem_1104 _ _ _ _).unique ?_
  convert ρ.aux_eq_lem_1104 ⟨0, 0⟩ (aux_sym_7026 0 e) c b using 1
  ext A
  constructor
  · rintro ⟨z, hz, rfl⟩
    exact ⟨z * y, mul_nonneg hz hy.le, by simp only [aux_sym_7026, smul_smul, mul_assoc]⟩
  · rintro ⟨z, hz, rfl⟩
    refine ⟨z / y, div_nonneg hz hy.le, ?_⟩
    simp only [aux_sym_7026, smul_smul, ← mul_assoc, div_mul_cancel₀ z hy.ne']

def aux_decl_195 (e : E) (b : ℝ) : ℝ := (ρ.M.rel (ρ.aux_decl_365 e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩)).toReal

theorem aux_le_lem_5532 (e : E) (b : ℝ) : 0 ≤ aux_decl_195 ρ e b := ENNReal.toReal_nonneg

abbrev AuxNs6111 : Type 1 := AuxNs218 ρ.M (ρ.U ⟨0, 0⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.K ⟨0, 0⟩)

end order

variable (h : AuxNs3507 r) (ρ : AuxNs2179 r)
include h

theorem norm_exp_lem_3 (ξ : E) (c : ℝ) :
    ρ.M.rel (ρ.U ⟨ξ, c⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = ENNReal.ofReal (Real.exp (c + ‖ξ‖ ^ 2 / 2)) := by
  rw [ρ.M.aux_eq_lem_15046, ρ.aux_lem_32056, h.aux_eq_lem_117, sub_zero, sub_zero]

theorem aux_eq_lem_7330 : ρ.M.rel (ρ.U ⟨0, 0⟩ ⊔ ρ.K ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) = 1 := by simp [norm_exp_lem_3 h]

theorem aux_nonempty_lem_79 : Nonempty (AuxNs6111 ρ) := aux_lem_6461 _ _ _ le_sup_right (by simp [aux_eq_lem_7330 h])

theorem aux_ne_lem_20 (e : E) (b c : ℝ) : ρ.M.rel (ρ.aux_decl_365 e b ⟨0, c⟩) (ρ.K ⟨0, 0⟩) ≠ ∞ :=
  ne_top_of_le_ne_top (by rw [norm_exp_lem_3 h]; exact ENNReal.ofReal_ne_top) (ρ.M.aux_le_lem_5168 (aux_le_lem_2530 ρ e b c) _)

theorem ennreal_eq_lem_8 (e : E) (b : ℝ) : ENNReal.ofReal (aux_decl_195 ρ e b) = ρ.M.rel (ρ.aux_decl_365 e b ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) :=
  ENNReal.ofReal_toReal (aux_ne_lem_20 h ρ e b 0)

theorem aux_lem_23575 (e : E) : Antitone (aux_decl_195 ρ e) := fun _ _ hb =>
  ENNReal.toReal_mono (aux_ne_lem_20 h ρ e _ 0) (ρ.M.aux_le_lem_5168 (aux_lem_25706 ρ e le_rfl hb) _)

theorem aux_le_lem_2752 (e : E) (b : ℝ) : aux_decl_195 ρ e b ≤ 1 := by
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [ENNReal.ofReal_one, ← aux_eq_lem_7330 h ρ]
  exact ρ.M.aux_le_lem_5168 (aux_le_lem_2530 ρ _ _ _) _

theorem aux_le_lem_8554 (e : E) (b : ℝ) : aux_decl_195 ρ e b ≤ Real.exp (‖e‖ ^ 2 / 2) * Real.exp (-b) := by
  have := ρ.M.aux_le_lem_5168 (aux_le_lem_7357 ρ e b (-b)) (ρ.K ⟨0, 0⟩)
  rw [neg_add_cancel, norm_exp_lem_3 h, add_comm, Real.exp_add] at this
  exact ENNReal.toReal_le_of_le_ofReal (by positivity) this

private theorem aux_lem_19248 (e : E) (b b' : ℝ) : aux_decl_195 ρ e b + aux_decl_195 ρ (-e) b' =
    (ρ.M.rel (ρ.aux_decl_365 e b ⟨0, 0⟩ ⊔ ρ.aux_decl_365 (-e) b' ⟨0, 0⟩) (ρ.K ⟨0, 0⟩) +
      ρ.M.rel (ρ.aux_decl_365 e b ⟨0, 0⟩ ⊓ ρ.aux_decl_365 (-e) b' ⟨0, 0⟩) (ρ.K ⟨0, 0⟩)).toReal := by
  rw [aux_eq_lem_11512 (aux_le_lem_459 ρ _ _ _) (aux_le_lem_459 ρ _ _ _),
    ENNReal.toReal_add (aux_ne_lem_20 h ρ _ _ _) (aux_ne_lem_20 h ρ _ _ _), aux_decl_195, aux_decl_195]

theorem aux_le_lem_10568 (e : E) (b : ℝ) : 1 ≤ aux_decl_195 ρ e b + aux_decl_195 ρ (-e) (-b) := by
  rw [aux_lem_19248 h, h.aux_eq_lem_15607, aux_eq_lem_7330 h, ENNReal.toReal_add ENNReal.one_ne_top
    (ne_top_of_le_ne_top (aux_ne_lem_20 h ρ _ _ _) (ρ.M.aux_le_lem_5168 inf_le_left _))]
  simp

theorem aux_le_lem_7923 (e : E) {b b' : ℝ} (hb : b' < b) : aux_decl_195 ρ e b + aux_decl_195 ρ (-e) (-b') ≤ 1 := by
  have indep : ρ.aux_decl_365 e b ⟨0, 0⟩ ⊓ ρ.aux_decl_365 (-e) (-b') ⟨0, 0⟩ ≤ ρ.K ⟨0, 0⟩ := by
    simpa using h.aux_le_lem_256 ρ e hb (fun _ : Unit => ⟨0, 0⟩) (fun _ : Unit => ⟨0, 0⟩)
  rw [aux_lem_19248 h, ρ.M.aux_sym_7315 indep, add_zero]
  refine ENNReal.toReal_le_of_le_ofReal zero_le_one ?_
  rw [ENNReal.ofReal_one, ← aux_eq_lem_7330 h ρ]
  exact ρ.M.aux_le_lem_5168 (sup_le (aux_le_lem_2530 ρ _ _ _) (aux_le_lem_2530 ρ _ _ _)) _

theorem norm_exp_le_lem_39 (e : E) (b : ℝ) : 1 - aux_decl_195 ρ e b ≤ Real.exp (‖e‖ ^ 2 / 2) * Real.exp b := by
  have h₁ := aux_le_lem_10568 h ρ e b
  have h₂ := aux_le_lem_8554 h ρ (-e) (-b)
  rw [norm_neg, neg_neg] at h₂
  linarith

variable {ρ} (W : AuxNs6111 ρ)

theorem aux_eq_lem_10694 : aux_sym_127 (W.N.Sub Unit) = 1 := by rw [aux_eq_lem_6466 W le_sup_right, aux_eq_lem_7330 h, ENNReal.toReal_one]

omit h in
theorem aux_eq_lem_4274 (e : E) (b : ℝ) : val (W.read Unit (ρ.aux_decl_365 e b ⟨0, 0⟩)) = aux_decl_195 ρ e b :=
  aux_eq_lem_519 W (aux_le_lem_459 ρ _ _ _) (aux_le_lem_2530 ρ _ _ _)

omit h in
private theorem aux_lem_28515 (e : E) : Antitone fun b => W.read Unit (ρ.aux_decl_365 e b ⟨0, 0⟩) :=
  fun _ _ hb => (W.read Unit).mono (aux_lem_25706 ρ e le_rfl hb)

private theorem i_inf_eq_lem_19 (e : E) (b : ℝ) :
    W.read Unit (ρ.aux_decl_365 e b ⟨0, 0⟩) = ⨅ b' ∈ Iio b, W.read Unit (ρ.aux_decl_365 e b' ⟨0, 0⟩) := by
  refine le_antisymm (le_iInf₂ fun b' hb => aux_lem_28515 W e (le_of_lt hb)) ?_
  obtain ⟨S, hS, hS', eq⟩ := W.surj Unit (⨅ b' ∈ Iio b, W.read Unit (ρ.aux_decl_365 e b' ⟨0, 0⟩))
  rw [AuxStruct26.Sub.aux_eq_lem_16223] at hS hS'
  refine eq ▸ (W.read Unit).mono ((ρ.aux_lt_lem_1037 h.aux_sym_595 _ _ _ _).2 ?_)
  rintro _ ⟨b', hb, rfl⟩
  exact aux_le_lem_1544 W hS hS' (aux_le_lem_459 ρ e b' ⟨0, 0⟩) (aux_le_lem_2530 ρ _ _ _) (eq ▸ iInf₂_le b' hb)

private theorem i_sup_eq_lem_18 (e : E) : ⨆ b, W.read Unit (ρ.aux_decl_365 e b ⟨0, 0⟩) = ⊤ := by
  refine aux_sym_7861.aux_eq_lem_4176 ?_
  have lim : Tendsto (fun b => 1 - Real.exp (‖e‖ ^ 2 / 2) * Real.exp b) atBot (𝓝 1) := by
    simpa using (Real.tendsto_exp_atBot.const_mul (Real.exp (‖e‖ ^ 2 / 2))).const_sub 1
  rw [aux_eq_lem_10694 h]
  refine le_of_tendsto' lim fun b => le_trans ?_ (AuxStruct315.aux_le_lem_5883 (le_iSup _ b))
  rw [aux_eq_lem_4274]
  linarith [norm_exp_le_lem_39 h ρ e b]

private theorem i_inf_eq_lem_23 (e : E) : ⨅ b, W.read Unit (ρ.aux_decl_365 e b ⟨0, 0⟩) = ⊥ := by
  refine aux_sym_7861.aux_eq_lem_8696 ?_
  have lim : Tendsto (fun b => Real.exp (‖e‖ ^ 2 / 2) * Real.exp (-b)) atTop (𝓝 0) := by
    simpa using Real.tendsto_exp_neg_atTop_nhds_zero.const_mul (Real.exp (‖e‖ ^ 2 / 2))
  refine ge_of_tendsto' lim fun b => le_trans (AuxStruct315.aux_le_lem_5883 (iInf_le _ b)) ?_
  rw [aux_eq_lem_4274]
  exact aux_le_lem_8554 h ρ e b

omit h in
private theorem integrable_lem_38 (C : ℝ) : IntegrableOn (fun a : ℝ => a * (C * Real.exp (-a))) (Ioi 0) := by
  have := (Real.GammaIntegral_convergent (s := 2) two_pos).const_mul C
  refine IntegrableOn.congr_fun this (fun a _ => ?_) measurableSet_Ioi
  norm_num
  ring

private theorem integrable_lem_22 (e : E) : IntegrableOn (fun a => a * aux_decl_195 ρ e a) (Ioi 0) := by
  refine Integrable.mono' (integrable_lem_38 (Real.exp (‖e‖ ^ 2 / 2)))
    (measurable_id.mul (aux_lem_23575 h ρ e).measurable).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Ioi fun a ha => ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (le_of_lt ha) (aux_le_lem_5532 ρ e a))]
  exact mul_le_mul_of_nonneg_left (aux_le_lem_8554 h ρ e a) (le_of_lt ha)

private theorem integrable_lem_62 (e : E) : IntegrableOn (fun a => a * (1 - aux_decl_195 ρ e a)) (Iio 0) := by
  have int : IntegrableOn (fun a : ℝ => -a * (Real.exp (‖e‖ ^ 2 / 2) * Real.exp a)) (Iio 0) := by
    simpa using (integrable_lem_38 (Real.exp (‖e‖ ^ 2 / 2))).comp_neg
  refine Integrable.mono' int
    (measurable_id.mul ((aux_lem_23575 h ρ e).measurable.const_sub 1)).aestronglyMeasurable
    (ae_restrict_of_forall_mem measurableSet_Iio fun a ha => ?_)
  rw [norm_mul, Real.norm_of_nonpos (le_of_lt ha), Real.norm_of_nonneg (sub_nonneg.2 (aux_le_lem_2752 h ρ e a))]
  exact mul_le_mul_of_nonneg_left (norm_exp_le_lem_39 h ρ e a) (neg_nonneg.2 (le_of_lt ha))

theorem aux_lem_26945 (e : E) : AuxNs639 fun b => W.read Unit (ρ.aux_decl_365 e b ⟨0, 0⟩) where
  anti := aux_lem_28515 W e
  left := i_inf_eq_lem_19 h W e
  top := i_sup_eq_lem_18 h W e
  bot := i_inf_eq_lem_23 h W e
  integrable_fld := by simpa only [aux_eq_lem_4274] using integrable_lem_22 h e
  integrable_fld_2 := by simpa only [aux_eq_lem_4274, aux_eq_lem_10694 h] using integrable_lem_62 h e

def aux_sym_217 (e : E) : aux_sym_6440 (W.N.Sub Unit) := aux_sym_6440.aux_decl_157 _ (aux_lem_26945 h W e)

theorem aux_lem_27008 (e : E) (b : ℝ) : (aux_sym_217 h W e).step b = W.read Unit (ρ.aux_decl_365 e b ⟨0, 0⟩) := rfl

theorem aux_eq_lem_7120 (e : E) (b : ℝ) : (aux_sym_217 h W e).aux_decl_3.real (Ici b) = aux_decl_195 ρ e b := by
  rw [aux_sym_6440.aux_eq_lem_3850, aux_lem_27008, aux_eq_lem_4274]

instance (e : E) : IsProbabilityMeasure (aux_sym_217 h W e).aux_decl_3 :=
  isProbabilityMeasure_iff_real.2 (by rw [aux_sym_6440.aux_eq_lem_8542, aux_eq_lem_10694 h])

instance (ξ η : E) : IsProbabilityMeasure (aux_sym_6440.aux_decl_825 (aux_sym_217 h W ξ) (aux_sym_217 h W η)) :=
  isProbabilityMeasure_iff_real.2 (by rw [aux_sym_6440.aux_eq_lem_11026, aux_eq_lem_10694 h])

end aux_sym_4249.AuxNs65.AuxNs1264
