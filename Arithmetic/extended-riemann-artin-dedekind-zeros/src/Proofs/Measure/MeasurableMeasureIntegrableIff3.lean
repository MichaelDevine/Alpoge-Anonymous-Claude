module

public import Proofs.Measure.MeasurableMeasureIntegrableLe65
public import Proofs.Measure.MeasureFilterDistLe16

@[expose] public section

open Filter Topology MeasureTheory Set
open scoped NNReal ENNReal BigOperators
noncomputable section
namespace aux_sym_4249.aux_sym_6440.AuxNs820
open aux_sym_10020
variable {L : Type*} [aux_sym_7861 L]

variable {x x' : aux_sym_6440 L}

theorem aux_iff_lem_1675 : aux_sym_9799 x x' ↔ ∀ᵐ p ∂aux_decl_825 x x', p.1 + p.2 = 0 := by
  have hi : Integrable (fun p : ℝ × ℝ => (p.1 + p.2) ^ 2) (aux_decl_825 x x') :=
    ((aux_lem_11108 x x').add (aux_lem_1879 x x')).integrable_sq
  rw [aux_sym_9799, ← aux_iff_lem_479, ← pow_eq_zero_iff two_ne_zero, integral_eq_lem_94, aux_eq_lem_12986,
    integral_map (by fun_prop) (by fun_prop),
    integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _) hi]
  simp [EventuallyEq]

theorem aux_eq_lem_16051 (h : aux_sym_9799 x x') : aux_decl_825 x x' = x.aux_decl_3.map fun a => (a, -a) := by
  rw [← aux_eq_lem_11641 x x', Measure.map_map (by fun_prop) measurable_fst]
  refine Measure.map_id.symm.trans (Measure.map_congr ?_)
  filter_upwards [aux_iff_lem_1675.1 h] with p hp
  exact Prod.ext rfl (by simp; linarith)

theorem aux_eq_lem_16570 (h : aux_sym_9799 x x') : x'.aux_decl_3 = x.aux_decl_3.map Neg.neg := by
  rw [← aux_eq_lem_6242 x x', aux_eq_lem_16051 h, Measure.map_map measurable_snd (by fun_prop)]
  rfl

theorem aux_eq_lem_3383 (h : aux_sym_9799 x x') : x'.aux_sym_181 = -x.aux_sym_181 := by
  rw [integral_eq_lem_87 x x', integral_eq_lem_109 x x', ← integral_neg]
  exact integral_congr_ae (by filter_upwards [aux_iff_lem_1675.1 h] with p hp; linarith)

theorem aux_eq_lem_8604 (h : aux_sym_9799 x x') (a b : ℝ) :
    val (x.step a ⊓ x'.step (-b)) = x.aux_decl_3.real (Icc a b) := by
  rw [← aux_eq_lem_1601, aux_eq_lem_16051 h,
    map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
  congr 1
  ext
  simp

theorem aux_le_lem_10547 (h : aux_sym_9799 x x') (a : ℝ) : aux_sym_127 L ≤ val (x.step a) + val (x'.step (-a)) := by
  have h2 : val (x'.step (-a)) = x.aux_decl_3.real (Iic a) := by
    rw [← aux_eq_lem_3850, aux_eq_lem_16570 h, map_measureReal_apply measurable_neg measurableSet_Ici]
    simp
  linarith [aux_eq_lem_10225 x a, measureReal_mono (μ := x.aux_decl_3) (Iio_subset_Iic_self (a := a))]

theorem aux_eq_lem_11153 (h : aux_sym_9799 x x') {a b : ℝ} (hab : x.aux_decl_3 (Icc a b) = 0) :
    x.step a ⊓ x'.step (-b) = ⊥ :=
  aux_sym_7861.aux_eq_lem_16269 (by rw [aux_eq_lem_8604 h, measureReal_def, hab]; simp)

private theorem aux_eq_lem_15248 {S T : L} (h : S ⊓ T = ⊥) : val (S ⊔ T) = val S + val T := by
  simpa [h, aux_sym_7861.val_bot] using AuxStruct315.aux_sym_4634 S T

theorem aux_lem_10401 (h : aux_sym_9799 x x') {a : ℝ} (ha : x.aux_decl_3 {a} = 0) :
    IsCompl (x.step a) (x'.step (-a)) := by
  have hd : x.step a ⊓ x'.step (-a) = ⊥ := aux_eq_lem_11153 h (by rwa [Icc_self])
  exact IsCompl.of_eq hd
    (aux_sym_7861.aux_eq_lem_10454 ((aux_le_lem_10547 h a).trans (aux_eq_lem_15248 hd).ge))

private def aux_sym_325 (c : ℝ) : ℝ → ℝ := fun b => if c < b then 1 else 0

private theorem aux_lem_8867 (c : ℝ) : AuxNs1460 (aux_sym_325 c) where
  mono b d _ := by
    unfold aux_sym_325
    split_ifs <;> linarith
  aux_sym_1741 := ⟨1, fun b => by
    unfold aux_sym_325
    split_ifs <;> simp
    positivity⟩

private theorem aux_iff_lem_1008 {c b : ℝ} : 1 ≤ aux_sym_325 c b ↔ c < b := by
  unfold aux_sym_325
  split_ifs <;> simp [*]

private theorem aux_lem_14963 : AuxNs1460 (id : ℝ → ℝ) :=
  ⟨monotone_id, 1, fun a => by simp only [id, one_mul]; linarith⟩

theorem i_sup_mem_lem_3 (h : aux_sym_9799 x x') (a : ℝ) : IsCompl (x.step a) (⨆ b ∈ Ioi (-a), x'.step b) := by
  have hl := aux_lem_8867 (-a)
  have hlm := hl.mono.measurable
  have hT : (comp _ hl x').step 1 = ⨆ b ∈ Ioi (-a), x'.step b := by
    simp [aux_sym_9987, aux_iff_lem_1008]
  have key := aux_eq_lem_11156 id _ aux_lem_14963 hl x x'
  rw [aux_eq_lem_174, aux_eq_lem_16051 h, Measure.map_map (by fun_prop) (by fun_prop)] at key
  have hT' : val (⨆ b ∈ Ioi (-a), x'.step b) = x.aux_decl_3.real (Iio a) := by
    rw [← hT, ← aux_eq_lem_8665 x, key,
      map_measureReal_apply (by fun_prop) (MeasurableSet.univ.prod measurableSet_Ici)]
    congr 1
    ext
    simp [aux_iff_lem_1008]
  have hinf : val (x.step a ⊓ ⨆ b ∈ Ioi (-a), x'.step b) = 0 := by
    rw [← hT, ← aux_eq_lem_1601 x, key,
      map_measureReal_apply (by fun_prop) (measurableSet_Ici.prod measurableSet_Ici)]
    convert measureReal_empty (μ := x.aux_decl_3)
    ext
    simp [aux_iff_lem_1008]
  have hd := aux_sym_7861.aux_eq_lem_16269 hinf.le
  refine IsCompl.of_eq hd (aux_sym_7861.aux_eq_lem_10454 ?_)
  rw [aux_eq_lem_15248 hd, hT']
  linarith [aux_eq_lem_10225 x a]

private theorem aux_le_lem_7052 {a b : ℝ} (h : IsCompl (x.step a) (x'.step b)) :
    ∀ᵐ p ∂aux_decl_825 x x', ¬(a ≤ p.1 ∧ b ≤ p.2) ∧ (a ≤ p.1 ∨ b ≤ p.2) := by
  have hinf : (aux_decl_825 x x').real (Ici a ×ˢ Ici b) = 0 := by
    rw [aux_eq_lem_1601, h.inf_eq_bot, aux_sym_7861.val_bot]
  have hu := measureReal_union_add_inter (μ := aux_decl_825 x x') (s := Ici a ×ˢ (univ : Set ℝ))
    (MeasurableSet.univ.prod (measurableSet_Ici (a := b)))
  rw [prod_inter_prod, inter_univ, univ_inter, hinf, aux_eq_lem_4120, aux_eq_lem_8665] at hu
  have hc : (aux_decl_825 x x').real (Ici a ×ˢ univ ∪ univ ×ˢ Ici b)ᶜ = 0 := by
    rw [measureReal_compl
      ((measurableSet_Ici.prod .univ).union (MeasurableSet.univ.prod measurableSet_Ici)), aux_eq_lem_11026]
    linarith [h.sup_eq_top ▸ aux_eq_lem_15248 h.inf_eq_bot, show val (⊤ : L) = aux_sym_127 L from rfl]
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 ((measureReal_eq_zero_iff).1 hinf),
    mem_ae_iff.2 ((measureReal_eq_zero_iff).1 hc)] with p h1 h2
  exact ⟨h1, by simpa using h2⟩

theorem aux_lem_25392 {D : Set ℝ} (hD : Dense D)
    (h : ∀ a ∈ D, IsCompl (x.step a) (x'.step (-a))) : aux_sym_9799 x x' := by
  obtain ⟨t, h_step_13995, htc, htd⟩ := hD.exists_countable_dense_subset
  have := htc.to_subtype
  rw [aux_iff_lem_1675]
  filter_upwards [ae_all_iff.2 fun a : t => aux_le_lem_7052 (h a (h_step_13995 a.2))] with p hp
  by_contra aux_sym_8036
  rcases lt_or_gt_of_ne aux_sym_8036 with hlt | hgt
  · obtain ⟨a, ha, h1, h2⟩ := htd.exists_between (show p.1 < -p.2 by linarith)
    rcases (hp ⟨a, ha⟩).2 with h3 | h3 <;> simp only at h3 <;> linarith
  · obtain ⟨a, ha, h1, h2⟩ := htd.exists_between (show -p.2 < p.1 by linarith)
    exact (hp ⟨a, ha⟩).1 ⟨h2.le, by simp only; linarith⟩

theorem aux_lem_15066 (h : aux_sym_9799 x x') (φ : ℝ → ℝ) (hφ : AuxNs1460 φ) (hφ' : AuxNs1460 fun a => -φ (-a)) :
    aux_sym_9799 (comp φ hφ x) (comp _ hφ' x') := by
  have h_step_32964 := hφ.mono.measurable
  have h_step_9129 := hφ'.mono.measurable
  rw [aux_iff_lem_1675, aux_eq_lem_11156,
    ae_map_iff (by fun_prop) (measurableSet_eq_fun (by fun_prop) measurable_const)]
  filter_upwards [aux_iff_lem_1675.1 h] with p hp
  simp [show -p.2 = p.1 by linarith]

theorem aux_eq_zero_lem_966 (x : aux_sym_6440 L) : ∀ᵐ a, x.aux_decl_3 {a} = 0 := by
  have hc : Set.Countable {a : ℝ | 0 < x.aux_decl_3 {a}} :=
    Measure.countable_meas_pos_of_disjoint_iUnion (fun _ => measurableSet_singleton _)
      (fun a b hab => disjoint_singleton.2 hab)
  rw [ae_iff]
  simpa [pos_iff_ne_zero] using hc.measure_zero volume

end aux_sym_4249.aux_sym_6440.AuxNs820
