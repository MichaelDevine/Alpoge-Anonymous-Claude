module

public import Proofs.Measure.MeasureIntegrableIntegral41

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_6440.AuxNs6457
variable {L : Type*} [aux_sym_7861 L]

theorem aux_le_lem_7648 (x y : aux_sym_6440 L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (aux_sym_39 x y).step (a + b) := by
  rw [aux_eq_lem_6176]
  exact le_iInf₂ fun c hc => le_iSup_of_le a (inf_le_inf_left _ (y.anti (by linarith [mem_Iio.1 hc])))

theorem aux_lem_504 {x y z : aux_sym_6440 L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) : aux_sym_39 x y ≤ z := fun c => by
  rw [aux_eq_lem_6176, z.left c]
  refine iInf₂_mono fun c' _ => iSup_le fun a => ?_
  simpa using h a (c' - a)

theorem aux_le_lem_80 {x x' y y' : aux_sym_6440 L} (h : x ≤ x') (h' : y ≤ y') : aux_sym_39 x y ≤ aux_sym_39 x' y' :=
  aux_lem_504 fun a b => (inf_le_inf (h a) (h' b)).trans (aux_le_lem_7648 x' y' a b)

theorem aux_eq_lem_208 (x : aux_sym_6440 L) (c : ℝ) : aux_sym_39 x (const c) = x.aux_sym_366 c := by
  refine le_antisymm (aux_lem_504 fun a b => ?_) fun a => ?_
  · rcases le_or_gt b c with h | h
    · exact inf_le_left.trans (x.anti (by linarith))
    · rw [aux_eq_lem_3421 h, inf_bot_eq]; exact bot_le
  · have := aux_le_lem_7648 x (const c) (a - c) c
    rwa [aux_eq_lem_12571 le_rfl, inf_top_eq, sub_add_cancel] at this

theorem aux_le_lem_4228 (x y : aux_sym_6440 L) (c : ℝ) : aux_sym_39 (x.aux_sym_366 c) y ≤ (aux_sym_39 x y).aux_sym_366 c :=
  aux_lem_504 fun a b => by
    rw [aux_sym_3903, aux_sym_3903, ← sub_add_eq_add_sub]
    exact aux_le_lem_7648 x y (a - c) b

theorem aux_eq_lem_13379 (x y : aux_sym_6440 L) (c : ℝ) : aux_sym_39 (x.aux_sym_366 c) y = (aux_sym_39 x y).aux_sym_366 c := by
  refine le_antisymm (aux_le_lem_4228 x y c) fun a => ?_
  have := aux_le_lem_4228 (x.aux_sym_366 c) y (-c) (a - c)
  rwa [aux_eq_lem_752, add_neg_cancel, aux_eq_lem_6083, aux_sym_3903, sub_neg_eq_add, sub_add_cancel] at this

section Comp
variable {φ : ℝ → ℝ} (h : AuxNs1460 φ) (x : aux_sym_6440 L) {a : ℝ}

theorem aux_le_lem_7347 {b : ℝ} (hb : a ≤ φ b) : x.step b ≤ (comp φ h x).step a :=
  le_iSup₂ (f := fun b (_ : b ∈ {b | a ≤ φ b}) => x.step b) b hb

theorem aux_eq_lem_2375 {c : ℝ} (hc : ∀ b, a ≤ φ b ↔ c ≤ b) : (comp φ h x).step a = x.step c :=
  le_antisymm (iSup₂_le fun b hb => x.anti ((hc b).1 hb)) (aux_le_lem_7347 h x ((hc c).2 le_rfl))

theorem aux_eq_lem_6517 (ha : ∀ b, a ≤ φ b) : (comp φ h x).step a = ⊤ :=
  top_le_iff.1 (x.top ▸ iSup_le fun b => aux_le_lem_7347 h x (ha b))

theorem aux_eq_lem_3108 (ha : ∀ b, φ b < a) : (comp φ h x).step a = ⊥ :=
  le_bot_iff.1 (iSup₂_le fun b hb => absurd hb (ha b).not_ge)

theorem aux_le_lem_5881 {S T : L} (hS : ∀ b, a ≤ φ b → x.step b ⊓ S ≤ T) : (comp φ h x).step a ⊓ S ≤ T := by
  rw [aux_sym_9987, iSup_subtype']
  rcases isEmpty_or_nonempty {b // b ∈ {b | a ≤ φ b}} with he | aux_sym_8036
  · simp
  · have dir : Directed (· ≤ ·) fun b : {b // b ∈ {b | a ≤ φ b}} => x.step b :=
      (x.anti.comp_monotone (Subtype.mono_coe _)).directed_le
    rw [inf_comm, aux_sym_7861.i_sup_eq_lem_11 dir]
    exact iSup_le fun b => (inf_comm S _).trans_le (hS b b.2)

end Comp

theorem aux_eq_lem_174 (h : AuxNs1460 id) (x : aux_sym_6440 L) : comp id h x = x := by
  ext a; exact aux_eq_lem_2375 h x fun _ => Iff.rfl

theorem eq_of_nnreal_lem_535 (t : ℝ≥0) (h : AuxNs1460 fun a => t * a) (x : aux_sym_6440 L) : aux_sym_226 t x = comp _ h x := by
  ext a
  rcases eq_or_ne t 0 with rfl | ht
  · rw [aux_lem_33349, ite_eq_left rfl]
    rcases le_or_gt a 0 with ha | ha
    · rw [aux_eq_lem_12571 ha, aux_eq_lem_6517 h x fun b => by simpa using ha]
    · rw [aux_eq_lem_3421 ha, aux_eq_lem_3108 h x fun b => by simpa using ha]
  · have pos : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    rw [eq_of_nnreal_lem_444 ht, aux_eq_lem_2375 h x fun b => (div_le_iff₀' pos).symm]

theorem eq_of_nnreal_lem_430 (A : ℝ≥0) (h : AuxNs1460 fun a => max (-A) (min A a)) (x : aux_sym_6440 L) : aux_decl_133 A x = comp _ h x := by
  ext a
  rw [aux_sym_7525]
  split_ifs with h₁ h₂
  · rw [aux_eq_lem_6517 h x fun b => h₁.trans (le_max_left _ _)]
  · rw [aux_eq_lem_2375 h x (c := a) fun b => by simp [h₁, h₂]]
  · rw [aux_eq_lem_3108 h x fun b =>
      max_lt (not_le.1 h₁) ((min_le_left _ _).trans_lt (not_le.1 h₂))]

theorem aux_eq_lem_2663 {δ θ : ℝ} (hδ : 0 < δ) (h : AuxNs1460 fun a => θ + δ * ⌊(a - θ) / δ⌋) (x : aux_sym_6440 L) :
    aux_decl_82 δ θ hδ x = comp _ h x := by
  ext a
  rw [aux_eq_lem_12189, aux_eq_lem_2375 h x fun b => ?_]
  rw [← sub_le_iff_le_add', ← div_le_iff₀' hδ, ← Int.ceil_le, Int.le_floor, le_div_iff₀' hδ, le_sub_iff_add_le']

theorem aux_le_lem_9365 {x y : aux_sym_6440 L} {δ : ℝ} (h : x ≤ y.aux_sym_366 δ) : ∀ᵐ p ∂aux_decl_825 x y, p.1 ≤ p.2 + δ := by
  have null : ∀ a : ℚ, ∀ᵐ p ∂aux_decl_825 x y, p ∉ Ici (a : ℝ) ×ˢ univ \ Ici (a : ℝ) ×ˢ Ici (a - δ) := fun a => by
    refine measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 ?_)
    rw [measureReal_sdiff (prod_mono le_rfl (subset_univ _)) (measurableSet_Ici.prod measurableSet_Ici),
      aux_eq_lem_4120, aux_eq_lem_1601, ← aux_sym_3903, inf_eq_left.2 (h a), sub_self]
  filter_upwards [ae_all_iff.2 null] with p hp
  by_contra hlt
  obtain ⟨a, h₂, h₁⟩ := exists_rat_btwn (not_le.1 hlt)
  exact hp a ⟨⟨h₁.le, mem_univ _⟩, fun hmem => h₂.not_ge (sub_le_iff_le_add.1 hmem.2)⟩

theorem integrable_lem_87 (x y : aux_sym_6440 L) : Integrable (fun p : ℝ × ℝ => p.1) (aux_decl_825 x y) :=
  (aux_lem_11108 x y).integrable one_le_two

theorem integrable_lem_50 (x y : aux_sym_6440 L) : Integrable (fun p : ℝ × ℝ => p.2) (aux_decl_825 x y) :=
  (aux_lem_1879 x y).integrable one_le_two

theorem integral_eq_lem_109 (x y : aux_sym_6440 L) : x.aux_sym_181 = ∫ p, p.1 ∂aux_decl_825 x y := by
  rw [aux_sym_181, ← aux_eq_lem_11641 x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem integral_eq_lem_87 (x y : aux_sym_6440 L) : y.aux_sym_181 = ∫ p, p.2 ∂aux_decl_825 x y := by
  rw [aux_sym_181, ← aux_eq_lem_6242 x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem aux_eq_lem_3528 {x y : aux_sym_6440 L} (h : x ≤ y) (hm : y.aux_sym_181 ≤ x.aux_sym_181) : x = y := by
  have le : ∀ᵐ p ∂aux_decl_825 x y, p.1 ≤ p.2 := by
    simpa using aux_le_lem_9365 (δ := 0) (by rwa [aux_eq_lem_6083])
  have eq : (fun p : ℝ × ℝ => p.1) =ᵐ[aux_decl_825 x y] fun p => p.2 := by
    rw [← integral_eq_iff_of_ae_le (integrable_lem_87 x y) (integrable_lem_50 x y) le]
    refine le_antisymm (integral_mono_ae (integrable_lem_87 x y) (integrable_lem_50 x y) le) ?_
    rwa [← integral_eq_lem_109, ← integral_eq_lem_87]
  have aux_sym_8186 : x.aux_decl_3 = y.aux_decl_3 := by
    rw [← aux_eq_lem_11641 x y, ← aux_eq_lem_6242 x y]
    exact Measure.map_congr eq
  ext a
  exact AuxStruct315.aux_eq_lem_1841 (h a) (by rw [← aux_eq_lem_3850, ← aux_eq_lem_3850, aux_sym_8186])

theorem aux_eq_lem_8811 (x y : aux_sym_6440 L) : (aux_sym_39 x y).aux_sym_181 = x.aux_sym_181 + y.aux_sym_181 := by
  rw [aux_sym_181, aux_lem_28969, integral_map (by fun_prop) (by fun_prop),
    integral_add (integrable_lem_87 x y) (integrable_lem_50 x y), ← integral_eq_lem_109, ← integral_eq_lem_87]

theorem aux_eq_lem_1199 {φ : ℝ → ℝ} (h : AuxNs1460 φ) (x : aux_sym_6440 L) : (comp φ h x).aux_decl_3 = x.aux_decl_3.map φ := by
  have m := h.mono.measurable
  rw [aux_decl_3, aux_eq_lem_11156, aux_decl_3, Measure.map_map measurable_fst (by fun_prop), Measure.map_map m measurable_fst]
  rfl

theorem integrable_lem_30 {φ : ℝ → ℝ} (h : AuxNs1460 φ) (x : aux_sym_6440 L) : Integrable φ x.aux_decl_3 := by
  have := (aux_lem_10232 (comp φ h x)).integrable one_le_two
  rw [aux_eq_lem_1199] at this
  exact this.comp_measurable h.mono.measurable

theorem aux_eq_lem_10868 {φ : ℝ → ℝ} (h : AuxNs1460 φ) (x : aux_sym_6440 L) : (comp φ h x).aux_sym_181 = ∫ a, φ a ∂x.aux_decl_3 := by
  rw [aux_sym_181, aux_eq_lem_1199, integral_map h.mono.measurable.aemeasurable (by fun_prop)]

theorem aux_eq_lem_5947 (φ ψ : ℝ → ℝ) (hφ : AuxNs1460 φ) (hψ : AuxNs1460 ψ) (h : AuxNs1460 (φ + ψ)) (V x : aux_sym_6440 L) :
    aux_sym_39 (comp φ hφ V) (aux_sym_39 (comp ψ hψ V) x) = aux_sym_39 (comp (φ + ψ) h V) x := by
  refine (aux_eq_lem_3528 (aux_lem_504 fun u v => aux_le_lem_5881 h V fun b hb => ?_) (le_of_eq ?_)).symm
  · calc V.step b ⊓ x.step v = V.step b ⊓ (V.step b ⊓ x.step v) := by rw [← inf_assoc, inf_idem]
      _ ≤ (comp φ hφ V).step (φ b) ⊓ ((comp ψ hψ V).step (ψ b) ⊓ x.step v) :=
        inf_le_inf (aux_le_lem_7347 hφ V le_rfl) (inf_le_inf_right _ (aux_le_lem_7347  hψ V le_rfl))
      _ ≤ (comp φ hφ V).step (φ b) ⊓ (aux_sym_39 (comp ψ hψ V) x).step (ψ b + v) := inf_le_inf_left _ (aux_le_lem_7648 ..)
      _ ≤ (aux_sym_39 (comp φ hφ V) (aux_sym_39 (comp ψ hψ V) x)).step (φ b + (ψ b + v)) := aux_le_lem_7648 ..
      _ ≤ (aux_sym_39 (comp φ hφ V) (aux_sym_39 (comp ψ hψ V) x)).step (u + v) :=
        aux_sym_6440.anti _ (by rw [Pi.add_apply] at hb; linarith)
  · simp only [aux_eq_lem_8811, aux_eq_lem_10868, Pi.add_apply]
    rw [integral_add (integrable_lem_30 hφ V) (integrable_lem_30 hψ V), add_assoc]

theorem aux_eq_lem_883 (φ ψ : ℝ → ℝ) (hφ : AuxNs1460 φ) (hψ : AuxNs1460 ψ) (h : AuxNs1460 (φ + ψ)) (x : aux_sym_6440 L) :
    aux_sym_39 (comp φ hφ x) (comp ψ hψ x) = comp (φ + ψ) h x := by
  simpa only [aux_eq_lem_208, aux_eq_lem_6083] using aux_eq_lem_5947 φ ψ hφ hψ h x (const 0)

end aux_sym_6440.AuxNs6457
end aux_sym_4249
