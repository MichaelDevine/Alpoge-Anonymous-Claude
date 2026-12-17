module

public import Proofs.Measure.MeasureIntegrableIntegral97

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249
namespace aux_sym_6440.AuxNs6457
variable {L : Type*} [aux_sym_7861 L]

theorem aux_le_lem_7648 (x y : aux_sym_6440 L) (a b : ℝ) : x.step a ⊓ y.step b ≤ (aux_sym_39 x y).step (a + b) := by
  rw [aux_eq_lem_6176]
  exact le_iInf₂ fun c hc => le_iSup_of_le a
    (inf_le_inf_left _ (y.anti (by have := Set.mem_Iio.1 hc; linarith)))

theorem aux_lem_504 {x y z : aux_sym_6440 L} (h : ∀ a b, x.step a ⊓ y.step b ≤ z.step (a + b)) :
    aux_sym_39 x y ≤ z := by
  intro c
  rw [aux_eq_lem_6176, z.left c]
  exact iInf₂_mono fun c' _ => iSup_le fun a =>
    (h a (c' - a)).trans_eq (congrArg z.step (by ring))

theorem aux_le_lem_80 {x x' y y' : aux_sym_6440 L} (h : x ≤ x') (h' : y ≤ y') : aux_sym_39 x y ≤ aux_sym_39 x' y' :=
  aux_lem_504 fun a b => (inf_le_inf (h a) (h' b)).trans (aux_le_lem_7648 x' y' a b)

theorem aux_eq_lem_208 (x : aux_sym_6440 L) (c : ℝ) : aux_sym_39 x (const c) = x.aux_sym_366 c := by
  refine le_antisymm (aux_lem_504 fun a b => ?_) fun d => ?_
  · rw [aux_sym_3903, aux_sym_7735]
    split_ifs with hb
    · exact inf_le_left.trans (x.anti (by linarith))
    · simp
  · simpa [aux_sym_3903, aux_eq_lem_12571] using aux_le_lem_7648 x (const c) (d - c) c

theorem aux_le_lem_4228 (x y : aux_sym_6440 L) (c : ℝ) : aux_sym_39 (x.aux_sym_366 c) y ≤ (aux_sym_39 x y).aux_sym_366 c :=
  aux_lem_504 fun a b => by
    rw [aux_sym_3903, aux_sym_3903]
    exact (aux_le_lem_7648 x y (a - c) b).trans_eq (congrArg (aux_sym_39 x y).step (by ring))

theorem aux_eq_lem_13379 (x y : aux_sym_6440 L) (c : ℝ) : aux_sym_39 (x.aux_sym_366 c) y = (aux_sym_39 x y).aux_sym_366 c := by
  refine le_antisymm (aux_le_lem_4228 x y c) fun d => ?_
  simpa [aux_eq_lem_752] using aux_le_lem_4228 (x.aux_sym_366 c) y (-c) (d - c)

section Comp
variable {φ : ℝ → ℝ} (h : AuxNs1460 φ) (x : aux_sym_6440 L) {a : ℝ}

theorem aux_le_lem_7347 {b : ℝ} (hb : a ≤ φ b) : x.step b ≤ (comp φ h x).step a := by
  rw [aux_sym_9987]
  exact le_iSup₂_of_le b hb le_rfl

theorem aux_eq_lem_2375 {c : ℝ} (hc : ∀ b, a ≤ φ b ↔ c ≤ b) : (comp φ h x).step a = x.step c := by
  simp only [aux_sym_9987, hc]
  exact le_antisymm (iSup₂_le fun _ hb => x.anti hb) (le_iSup₂_of_le c (le_refl c) le_rfl)

theorem aux_eq_lem_6517 (ha : ∀ b, a ≤ φ b) : (comp φ h x).step a = ⊤ := by
  simp [aux_sym_9987, ha, x.top]

theorem aux_eq_lem_3108 (ha : ∀ b, φ b < a) : (comp φ h x).step a = ⊥ := by
  simp [aux_sym_9987, fun b => not_le.2 (ha b)]

theorem aux_le_lem_5881 {S T : L} (hS : ∀ b, a ≤ φ b → x.step b ⊓ S ≤ T) :
    (comp φ h x).step a ⊓ S ≤ T := by
  rw [aux_sym_9987, iSup_subtype', inf_comm]
  rcases isEmpty_or_nonempty {b // b ∈ {b : ℝ | a ≤ φ b}} with hB | hB
  · simp
  exact (aux_sym_7861.i_sup_eq_lem_11 (x.anti.comp_monotone (Subtype.mono_coe _)).directed_le
    S).trans_le (iSup_le fun b => (inf_comm _ _).trans_le (hS b b.2))

end Comp

private theorem aux_le_lem_10421 {φ ψ χ : ℝ → ℝ} (hφ : AuxNs1460 φ) (hψ : AuxNs1460 ψ) (hχ : AuxNs1460 χ) (x : aux_sym_6440 L)
    {a b c : ℝ} (hc : ∀ s t, a ≤ φ s → b ≤ ψ t → c ≤ χ (max s t)) :
    (comp φ hφ x).step a ⊓ (comp ψ hψ x).step b ≤ (comp χ hχ x).step c :=
  aux_le_lem_5881 hφ x fun s hs => by
    rw [inf_comm]
    refine aux_le_lem_5881 hψ x fun t ht => ?_
    refine le_trans ?_ (aux_le_lem_7347 hχ x (hc s t hs ht))
    rcases le_total s t with hst | hst <;> simp [hst]

theorem aux_eq_lem_174 (h : AuxNs1460 id) (x : aux_sym_6440 L) : comp id h x = x :=
  aux_sym_6440.ext (funext fun a => aux_eq_lem_2375 h x (c := a) fun _ => Iff.rfl)

theorem eq_of_nnreal_lem_535 (t : ℝ≥0) (h : AuxNs1460 fun a => t * a) (x : aux_sym_6440 L) : aux_sym_226 t x = comp _ h x := by
  refine aux_sym_6440.ext (funext fun a => ?_)
  simp only [aux_lem_33349, aux_sym_7735]
  split_ifs with ht ha
  · exact (aux_eq_lem_6517 h x fun b => by simpa [ht] using ha).symm
  · exact (aux_eq_lem_3108 h x fun b => by simpa [ht] using not_le.1 ha).symm
  · have ht' : (0 : ℝ) < t := NNReal.coe_pos.2 (pos_iff_ne_zero.2 ht)
    exact (aux_eq_lem_2375 h x fun b => (div_le_iff₀' ht').symm).symm

theorem eq_of_nnreal_lem_430 (A : ℝ≥0) (h : AuxNs1460 fun a => max (-A) (min A a)) (x : aux_sym_6440 L) :
    aux_decl_133 A x = comp _ h x := by
  refine aux_sym_6440.ext (funext fun a => ?_)
  rw [aux_sym_7525]
  have hA : (0 : ℝ) ≤ A := A.coe_nonneg
  split_ifs with h1 h2
  · exact (aux_eq_lem_6517 h x fun b => le_max_of_le_left h1).symm
  · refine (aux_eq_lem_2375 h x fun b => ⟨fun hb => ?_, fun hb => ?_⟩).symm
    · exact ((le_max_iff.1 hb).resolve_left h1).trans (min_le_right _ _)
    · exact le_max_of_le_right (le_min h2 hb)
  · exact (aux_eq_lem_3108 h x fun b =>
      (max_le (by linarith) (min_le_left _ _)).trans_lt (not_le.1 h2)).symm

theorem aux_eq_lem_2663 {δ θ : ℝ} (hδ : 0 < δ) (h : AuxNs1460 fun a => θ + δ * ⌊(a - θ) / δ⌋) (x : aux_sym_6440 L) :
    aux_decl_82 δ θ hδ x = comp _ h x := by
  refine aux_sym_6440.ext (funext fun a => ?_)
  rw [aux_eq_lem_12189]
  refine (aux_eq_lem_2375 h x fun b => ?_).symm
  rw [← sub_le_iff_le_add', ← div_le_iff₀' hδ, ← Int.ceil_le, Int.le_floor, le_div_iff₀' hδ,
    le_sub_iff_add_le']

theorem aux_le_lem_9365 {x y : aux_sym_6440 L} {δ : ℝ} (h : x ≤ y.aux_sym_366 δ) :
    ∀ᵐ p ∂aux_decl_825 x y, p.1 ≤ p.2 + δ := by
  have h0 : ∀ q : ℚ, aux_decl_825 x y (Ici (q : ℝ) ×ˢ Iio ((q : ℝ) - δ)) = 0 := fun q => by
    have hs : Ici (q : ℝ) ×ˢ Iio ((q : ℝ) - δ) =
        Ici (q : ℝ) ×ˢ univ \ Ici (q : ℝ) ×ˢ Ici ((q : ℝ) - δ) := by
      ext; simp +contextual [Prod.le_def, lt_sub_iff_add_lt]
    rw [← measureReal_eq_zero_iff, hs, measureReal_sdiff (prod_mono subset_rfl (subset_univ _))
      (measurableSet_Ici.prod measurableSet_Ici), aux_eq_lem_4120, aux_eq_lem_1601,
      inf_eq_left.2 ((h q).trans_eq (by simp)), sub_self]
  refine ae_iff.2 (measure_mono_null (fun p hp => ?_) (measure_iUnion_null h0))
  obtain ⟨q, aux_sym_1386, aux_sym_5010⟩ := exists_rat_btwn (not_le.1 hp)
  exact mem_iUnion.2 ⟨q, aux_sym_5010.le, mem_Iio.2 (by linarith)⟩

theorem integrable_lem_87 (x y : aux_sym_6440 L) : Integrable (fun p : ℝ × ℝ => p.1) (aux_decl_825 x y) :=
  (aux_lem_11108 x y).integrable one_le_two

theorem integrable_lem_50 (x y : aux_sym_6440 L) : Integrable (fun p : ℝ × ℝ => p.2) (aux_decl_825 x y) :=
  (aux_lem_1879 x y).integrable one_le_two

theorem integral_eq_lem_109 (x y : aux_sym_6440 L) : x.aux_sym_181 = ∫ p, p.1 ∂aux_decl_825 x y := by
  rw [aux_sym_181, ← aux_eq_lem_11641 x y, integral_map measurable_fst.aemeasurable (by fun_prop)]

theorem integral_eq_lem_87 (x y : aux_sym_6440 L) : y.aux_sym_181 = ∫ p, p.2 ∂aux_decl_825 x y := by
  rw [aux_sym_181, ← aux_eq_lem_6242 x y, integral_map measurable_snd.aemeasurable (by fun_prop)]

theorem aux_eq_lem_3528 {x y : aux_sym_6440 L} (h : x ≤ y) (hm : y.aux_sym_181 ≤ x.aux_sym_181) : x = y := by
  have hle : ∀ᵐ p ∂aux_decl_825 x y, p.1 ≤ p.2 := by
    simpa using aux_le_lem_9365 (x := x) (y := y) (δ := 0) (by simpa using h)
  have heq := (integral_eq_iff_of_ae_le (integrable_lem_87 x y) (integrable_lem_50 x y) hle).1
    (le_antisymm (integral_mono_ae (integrable_lem_87 x y) (integrable_lem_50 x y) hle)
      (by rwa [← integral_eq_lem_109, ← integral_eq_lem_87]))
  refine aux_sym_6440.ext (funext fun a => AuxStruct315.aux_eq_lem_1841 (h a) ?_)
  rw [← aux_eq_lem_8665 x y a, ← aux_eq_lem_4120 x y a]
  exact (congrArg ENNReal.toReal (measure_congr
    (eventuallyEqSet_iff.2 (heq.mono fun p hp => by simp [hp])))).symm.le

theorem aux_eq_lem_8811 (x y : aux_sym_6440 L) : (aux_sym_39 x y).aux_sym_181 = x.aux_sym_181 + y.aux_sym_181 := by
  rw [aux_sym_181, aux_lem_28969, integral_map (by fun_prop) (by fun_prop),
    integral_add (integrable_lem_87 x y) (integrable_lem_50 x y), ← integral_eq_lem_109, ← integral_eq_lem_87]

theorem aux_eq_lem_1199 {φ : ℝ → ℝ} (h : AuxNs1460 φ) (x : aux_sym_6440 L) : (comp φ h x).aux_decl_3 = x.aux_decl_3.map φ := by
  have hφ : Measurable φ := h.mono.measurable
  rw [aux_decl_3, aux_eq_lem_11156 φ φ h h x x, Measure.map_map measurable_fst (by fun_prop), aux_decl_3,
    Measure.map_map hφ measurable_fst]
  rfl

theorem integrable_lem_30 {φ : ℝ → ℝ} (h : AuxNs1460 φ) (x : aux_sym_6440 L) : Integrable φ x.aux_decl_3 := by
  obtain ⟨C, hC⟩ := h.aux_sym_1741
  refine Integrable.mono'
    (((integrable_const 1).add ((aux_lem_10232 x).integrable one_le_two).abs).const_mul C)
    h.mono.measurable.aestronglyMeasurable (ae_of_all _ fun a => ?_)
  simpa [Real.norm_eq_abs] using hC a

theorem aux_eq_lem_10868 {φ : ℝ → ℝ} (h : AuxNs1460 φ) (x : aux_sym_6440 L) : (comp φ h x).aux_sym_181 = ∫ a, φ a ∂x.aux_decl_3 := by
  rw [aux_sym_181, aux_eq_lem_1199, integral_map h.mono.measurable.aemeasurable (by fun_prop)]

private theorem aux_eq_lem_15815 {φ ψ : ℝ → ℝ} (hφ : AuxNs1460 φ) (hψ : AuxNs1460 ψ) (h : AuxNs1460 (φ + ψ))
    (x : aux_sym_6440 L) : (comp (φ + ψ) h x).aux_sym_181 = (comp φ hφ x).aux_sym_181 + (comp ψ hψ x).aux_sym_181 := by
  rw [aux_eq_lem_10868, aux_eq_lem_10868, aux_eq_lem_10868]
  exact integral_add (integrable_lem_30 hφ x) (integrable_lem_30 hψ x)

theorem aux_eq_lem_5947 (φ ψ : ℝ → ℝ) (hφ : AuxNs1460 φ) (hψ : AuxNs1460 ψ) (h : AuxNs1460 (φ + ψ)) (V x : aux_sym_6440 L) :
    aux_sym_39 (comp φ hφ V) (aux_sym_39 (comp ψ hψ V) x) = aux_sym_39 (comp (φ + ψ) h V) x := by
  refine (aux_eq_lem_3528 (aux_lem_504 fun a b => aux_le_lem_5881 h V fun s hs => ?_) ?_).symm
  · have hs' : a ≤ φ s + ψ s := hs
    refine le_trans ?_ ((aux_le_lem_7648 _ _ (φ s) (ψ s + b)).trans ((aux_sym_39 _ _).anti (by linarith)))
    exact le_inf (inf_le_left.trans (aux_le_lem_7347 hφ V le_rfl))
      ((inf_le_inf_right _ (aux_le_lem_7347 hψ V le_rfl)).trans (aux_le_lem_7648 _ x (ψ s) b))
  · rw [aux_eq_lem_8811, aux_eq_lem_8811, aux_eq_lem_8811, aux_eq_lem_15815 hφ hψ, add_assoc]

theorem aux_eq_lem_883 (φ ψ : ℝ → ℝ) (hφ : AuxNs1460 φ) (hψ : AuxNs1460 ψ) (h : AuxNs1460 (φ + ψ)) (x : aux_sym_6440 L) :
    aux_sym_39 (comp φ hφ x) (comp ψ hψ x) = comp (φ + ψ) h x := by
  refine aux_eq_lem_3528 (aux_lem_504 fun a b => aux_le_lem_10421 hφ hψ h x fun s t hs ht => ?_) ?_
  · exact add_le_add (hs.trans (hφ.mono (le_max_left s t))) (ht.trans (hψ.mono (le_max_right s t)))
  · rw [aux_eq_lem_8811, aux_eq_lem_15815 hφ hψ]

end aux_sym_6440.AuxNs6457
end aux_sym_4249
