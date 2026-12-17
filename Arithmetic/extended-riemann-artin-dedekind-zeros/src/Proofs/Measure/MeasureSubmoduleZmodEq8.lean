module
public import Proofs.Metric.ZmodPrimeDistNe3
public import Proofs.Measure.MeasureSubmoduleZmod7
public import Proofs.Metric.DistNnrealFinsetEq10
import Proofs.Topology.SubgroupZmodPrimeLe2

@[expose] public section
open scoped NNReal BigOperators
noncomputable section
namespace aux_sym_4249.AuxNs4096.MeasureSubmoduleNs3
open aux_sym_10020 aux_sym_1256 aux_sym_7945
variable {p m : ℕ} [Fact p.Prime] {W : zmodPrimeDef_17 p} {D : AuxNs413 W} {γ : ℝ → ℝ≥0} {lam : ℝ≥0}
  {ι : ℕ ↪ ℕ} {d : ℕ} {N C C' : aux_sym_10453 p m}

theorem aux_eq_lem_11951 (d : ℕ) : low p m d = aux_decl_431 (1 : aux_sym_2902 p m) fun _ : Fin d => m + 1 := by
  rw [low, Finsupp.supported_eq_span_single, aux_decl_431]
  simp only [aux_eq_lem_2083, ← Submodule.span_range_eq_iSup]
  exact congrArg _ (Set.ext fun a => ⟨fun ⟨i, hi, e⟩ => ⟨⟨i, hi⟩, e⟩, fun ⟨l, e⟩ => ⟨l, l.2, e⟩⟩)

theorem aux_lem_16883 {d d' : ℕ} (h : d ≤ d') : low p m d ≤ low p m d' := by
  exact Finsupp.supported_mono (Set.Iio_subset_Iio h)

theorem aux_lem_9004 (d : ℕ) : Disjoint (low p m d) (.span _ {aux_sym_253 d}) := by
  refine Submodule.disjoint_def.2 fun x hx hx' => ?_
  obtain ⟨c, rfl⟩ := Submodule.mem_span_singleton.1 hx'
  simpa [aux_sym_253] using (Finsupp.mem_supported' _ _).1 hx d (lt_irrefl d)

omit [Fact p.Prime] in
private theorem aux_eq_lem_1903 (d : ℕ) : low p m (d + 1) = .span _ {aux_sym_253 d} ⊔ low p m d := by
  rw [low, low, Finsupp.supported_eq_span_single, Finsupp.supported_eq_span_single,
    ← Submodule.span_insert, ← Set.image_insert_eq]
  congr 2
  ext l
  simp [le_iff_lt_or_eq, or_comm]

theorem aux_eq_lem_14034 (h : aux_sym_253 d ∈ C) : C ⊓ low p m (d + 1) = .span _ {aux_sym_253 d} ⊔ C ⊓ low p m d := by
  rw [aux_eq_lem_1903, inf_comm, sup_inf_assoc_of_le _ ((Submodule.span_singleton_le_iff_mem _ _).2 h),
    inf_comm]

theorem aux_eq_lem_1667 (h : ∀ l, d ≤ l → aux_sym_253 l ∈ C) (h' : ∀ l, d ≤ l → aux_sym_253 l ∈ C') :
    (C ⊔ C') ⊓ low p m d = C ⊓ low p m d ⊔ C' ⊓ low p m d := by
  have e : C ⊔ C' = C ⊓ low p m d ⊔ C' ⊓ low p m d ⊔ aux_sym_3399 1 d := by
    conv_lhs => rw [aux_eq_lem_689 h, aux_eq_lem_689 h']
    rw [sup_sup_sup_comm, sup_idem]
  rw [e, sup_inf_assoc_of_le _ (sup_le inf_le_right inf_le_right),
    (aux_lem_13876 d).symm.inf_eq_bot, sup_bot_eq]

theorem aux_eq_lem_13282 (h : N.FG) (C : aux_sym_10453 p m) : auxDef_5109 N C = auxDef_5109 N ⊥ - auxDef_5109 (N ⊓ C) ⊥ := by
  have e := aux_eq_lem_1478 (N'' := ⊥) bot_le (inf_le_left : N ⊓ C ≤ N) (.inl h)
  rw [aux_eq_lem_14021] at e
  linarith

theorem aux_eq_lem_2746 (h : ∀ l, d ≤ l → aux_sym_253 l ∈ C) :
    auxDef_5109 ⊤ C = auxDef_5109 (low p m d) ⊥ - auxDef_5109 (C ⊓ low p m d) ⊥ := by
  have le : aux_sym_3399 1 d ≤ C := Submodule.span_le.2 (by rintro _ ⟨l, hl, rfl⟩; exact h l hl)
  have top : (⊤ : aux_sym_10453 p m) = low p m d ⊔ C :=
    le_antisymm ((aux_lem_13876 d).sup_eq_top.ge.trans (sup_le_sup_left le _)) le_top
  rw [top, aux_eq_lem_14629, aux_eq_lem_13282 (aux_lem_15755 d), inf_comm (low p m d)]

theorem aux_eq_lem_11541 (hγ : aux_sym_8188 p γ) (le : ∀ μ, γ μ ≤ lam) :
    integralPrimeNnrealDef p γ γ + integralPrimeNnrealDef p γ (lam • nnrealIndicatorDef_3 p - γ) = lam * integralPrimeNnrealDef_3 p γ := by
  rw [← eq_of_nnreal_lem_165 hγ.1 ((aux_lem_31020.smul lam).aux_sym_60 hγ.1.1).1 hγ.1, integralPrimeNnrealDef, integralPrimeNnrealDef_3,
    ← MeasureTheory.integral_const_mul]
  refine MeasureTheory.integral_congr_ae (.of_forall fun μ => ?_)
  by_cases hμ : μ ∈ aux_decl_165 p
  · simp [nnrealIndicatorDef_3, hμ, add_tsub_cancel_of_le (le μ), mul_comm]
  · simp [hγ.2 μ hμ]

theorem aux_lem_19671 (l : ℕ) : AuxNs2909 (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m)) := by
  exact AuxNs1767.aux_lem_3304 ι 1 l

theorem of_finset_lem_240 (s : Finset ℕ) : AuxNs2970 fun l : s => aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m) := by
  exact (aux_iff_lem_1763.1 (AuxNs1767.of_finset_lem_372 ι 1 s)).2

theorem aux_lem_15738 {l : ℕ} (h : l < d) {y : W.M.F} (hy : aux_sym_34 (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m)) y) :
    aux_sym_34 (aux_sym_9859 (finsetDef_233 (p ^ (m + 1)) ι d)) y := by
  refine hy.mono (DistNnrealNs3.aux_lem_4118 (of_zmod_finset_lem_26 ι ?_))
  exact Finsupp.support_single_subset.trans (Finset.singleton_subset_iff.2 (Finset.mem_range.2 h))

theorem aux_eq_lem_1648 (q d : ℕ) : finsetDef_233 q ι (d + 1) = finsetDef_233 q ι d ∪ finsetDef_354 q ι {d} := by
  rw [finsetDef_233, finsetDef_233, finsetDef_354, Finset.range_add_one, Finset.image_insert, Finset.image_singleton,
    Finset.insert_eq, Finset.union_comm]

theorem aux_lem_31894 (q d : ℕ) : Disjoint (finsetDef_233 q ι d) (finsetDef_354 q ι {d}) := by
  exact of_finset_lem_106 (Finset.disjoint_singleton_right.2 (by simp))

theorem aux_lem_6768 (d : ℕ) : Indep (aux_sym_4243 ι (aux_sym_253 d : aux_sym_7019 p m)) (aux_sym_9859 (finsetDef_233 (p ^ (m + 1)) ι d)) := by
  exact of_finset_lem_76 (of_zmod_finset_lem_24 ι Finsupp.support_single_subset) (of_finset_lem_354 _)
    (aux_lem_31894 _ d).symm

theorem aux_eq_lem_5390 (d : ℕ) : aux_sym_9505 W (aux_sym_4243 ι (aux_sym_253 d : aux_sym_7019 p m)) = aux_sym_9505 W (aux_sym_9859 (finsetDef_354 (p ^ (m + 1)) ι {d})) := by
  rw [show aux_sym_4243 ι (aux_sym_253 d : aux_sym_7019 p m) = aux_sym_271 _ (ι d) from finsupp_eq_lem_8 ι d,
    ← (aux_lem_19882 (aux_le_lem_115 p m) (ι d)).top, eq_of_finset_lem_440, finsetDef_354, Finset.image_singleton]

variable [W.IsDense]

theorem eq_of_nnreal_finset_lem_4 {I : Finset aux_sym_247} {x y : W.M.F} (hx : AuxNs6681 I x) (hy : AuxNs6681 I y)
    (c : ℝ≥0) :
    x ⊞₂ (y ⊞₂ c • finsetDef_215 W I) = x ⊞₂ y ⊞₂ c • finsetDef_215 W I := by
  exact (aux_sym_10020.aux_sym_5591.aux_lem_58 (aux_lem_20007 (aux_eq_zero_lem_812 I) c) ((aux_lem_24732 hx).aux_lem_238 c)
    ((aux_lem_24732 hy).aux_lem_238 c)).symm

theorem finset_lem_12 {x : ℕ → W.M.F} (hx : ∀ l, AuxNs3846 (x l) ∧ aux_sym_34 (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m)) (x l))
    (d : ℕ) :
    AuxNs3846 (aux_sym_4518 (Finset.range d) x) ∧ aux_sym_34 (aux_sym_9859 (finsetDef_233 (p ^ (m + 1)) ι d)) (aux_sym_4518 (Finset.range d) x) := by
  exact ⟨(sum_eq_lem_318 (Z := fun l => aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m)) (of_finset_lem_240 _)
    fun l _ => aux_lem_32744 (hx l).1 (hx l).2).1,
    (aux_lem_5172 _).1.aux_sym_4518 fun l hl => aux_lem_15738 (Finset.mem_range.1 hl) (hx l).2⟩

variable (S : aux_sym_10109 D) (hγ : aux_sym_8188 p γ)
include hγ

theorem aux_lem_26873 (h : N ≤ low p m d) : aux_sym_34 (aux_sym_9859 (finsetDef_233 (p ^ (m + 1)) ι d)) (S.aux_sym_10777 γ ι N) := by
  refine (S.aux_eq_lem_5915 hγ (aux_lem_31501 (aux_lem_15755 d) h)).2.1.mono (DistNnrealNs3.aux_lem_4118
    fun _ _ agree => funext fun a => of_zmod_finset_lem_26 ι (fun l hl => ?_) agree)
  exact Finset.mem_range.2 ((Finsupp.mem_supported _ _).1 (h a.2) hl)

theorem aux_lem_9831 (h : N ≤ low p m d) : AuxNs6681 (finsetDef_233 (p ^ (m + 1)) ι d) (S.aux_sym_10777 γ ι N) := by
  exact (aux_lem_26873 S hγ h).aux_sym_7447 (of_finset_lem_354 _)

private theorem aux_lem_10041 {n : ℕ} {E : aux_sym_1797 → ZMod (p ^ n)} (lam : ℝ≥0) :
    Cone (S.aux_sym_1281 n E) (S.co γ lam n E) := by
  rw [aux_sym_10109.co, ← S.eq_of_nnreal_lem_527]
  exact (Cone.gen (.inl ⟨_, n, (aux_lem_31020.smul lam).aux_sym_60 hγ.1.1, le_rfl, rfl⟩)).box
    (.smul lam (.gen (.inr (.inl rfl))))

omit hγ in
private theorem of_zmod_lem_29 {n : ℕ} {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) {x y : W.M.F}
    (hx : Cone (S.aux_sym_1281 n E) x) (hy : Cone (S.aux_sym_1281 n E) y) : AuxNs2000 E x y :=
  have f := (S.aux_lem_5543 hE).2
  ⟨(f _ hx).1, (f _ hy).1, (f _ (hx.box hy)).1, (f _ hx).2, (f _ hy).2⟩

theorem aux_lem_6546 {n : ℕ} {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) :
    AuxNs3846 (S.G γ n n E) ∧ aux_sym_34 E (S.G γ n n E) := by
  exact (S.aux_lem_5543 hE).2 _ (.gen (.inl ⟨γ, n, hγ, le_rfl, rfl⟩))

theorem aux_lem_6079 {n : ℕ} {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) (lam : ℝ≥0) :
    AuxNs3846 (S.co γ lam n E) ∧ aux_sym_34 E (S.co γ lam n E) := by
  exact (S.aux_lem_5543 hE).2 _ (aux_lem_10041 S hγ lam)

theorem of_zmod_lem_14 (le : ∀ μ, γ μ ≤ lam) {n : ℕ} {E : aux_sym_1797 → ZMod (p ^ n)} (hE : AuxNs2909 E) :
    AuxNs2000 E (S.G γ n n E) (S.co γ lam n E) := by
  exact of_zmod_lem_29 S hE (.gen (.inl ⟨γ, n, hγ, le_rfl, rfl⟩)) (aux_lem_10041 S hγ lam)

theorem finset_lem_34 (d : ℕ) : S.aux_sym_10777 γ ι (low p m d) =
    aux_sym_4518 (Finset.range d) fun l => S.G γ (m + 1) (m + 1) (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m)) := by
  have flat : AuxNs3828 (Finset.univ.map (Fin.valEmbedding (n := d)))
      fun l => S.G γ (m + 1) (m + 1) (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m)) :=
    aux_lem_18019 (of_finset_lem_240 _) fun l _ => aux_lem_6546 S hγ (aux_lem_19671 l)
  rw [aux_eq_lem_11951, S.aux_eq_lem_9565 hγ fun _ => le_rfl, ← Nat.Iio_eq_range, ← Fin.map_valEmbedding_univ,
    flat.map]
  rfl

theorem aux_eq_lem_11531 (h : N ≤ low p m d) :
    S.aux_sym_10777 γ ι (.span _ {aux_sym_253 d} ⊔ N) = S.G γ (m + 1) (m + 1) (aux_sym_4243 ι (aux_sym_253 d : aux_sym_7019 p m)) ⊞₂ S.aux_sym_10777 γ ι N := by
  have mod := S.aux_eq_lem_13564 (ι := ι) hγ (Submodule.fg_span_singleton (aux_sym_253 d : aux_sym_7019 p m))
    (aux_lem_31501 (aux_lem_15755 d) h)
  rw [((aux_lem_9004 d).symm.mono_right h).eq_bot, S.aux_eq_zero_lem_2078 hγ, aux_sym_4274, ← aux_eq_lem_2083,
    S.aux_eq_lem_15536 hγ (a := (aux_sym_253 d : aux_sym_7019 p m)) (aux_lem_20529 1 d) le_rfl, aux_eq_lem_2083] at mod
  exact mod.symm

theorem finset_lem_86 (le : ∀ μ, γ μ ≤ lam) (d : ℕ) :
    S.aux_sym_10777 γ ι (low p m d) ⊞₂
        aux_sym_4518 (Finset.range d) (fun l => S.co γ lam (m + 1) (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m))) =
      lam • aux_sym_9505 W (aux_sym_9859 (finsetDef_233 (p ^ (m + 1)) ι d)) := by
  rw [finset_lem_34 S hγ, (sum_eq_lem_318 (of_finset_lem_240 _) fun l _ => of_zmod_lem_14 S hγ le (aux_lem_19671 l)).2.2,
    finset_lem_60 ι (aux_lem_851 d), aux_sym_670]
  exact aux_sym_7945.aux_eq_lem_11186 fun l _ => S.aux_eq_lem_2323 hγ le (aux_lem_19671 l)

theorem finset_le_lem_21 (h : N ≤ low p m d) : integralPrimeNnrealDef p γ (lam • nnrealIndicatorDef_3 p - γ) * auxDef_5109 N ⊥ ≤
    aux_sym_6129 (S.aux_sym_10777 γ ι N) (aux_sym_4518 (Finset.range d) fun l => S.co γ lam (m + 1) (aux_sym_4243 ι (aux_sym_253 l : aux_sym_7019 p m))) := by
  have co : aux_sym_8188 p (lam • nnrealIndicatorDef_3 p - γ) := (aux_lem_31020.smul lam).aux_sym_60 hγ.1.1
  have h_step_38134 := fun l (_ : l ∈ Finset.range d) => of_zmod_lem_29 S (aux_lem_19671 (ι := ι) (m := m) l)
    (.gen (.inl ⟨_, _, co, le_rfl, rfl⟩)) (.smul lam (.gen (.inr (.inl rfl))))
  simp only [aux_sym_10109.co, ← S.eq_of_nnreal_lem_527]
  rw [← (sum_eq_lem_318 (of_finset_lem_240 _) h_step_38134).2.2, ← finset_lem_34 S co]
  refine le_trans ?_ (aux_lem_27896 _ _ _)
  rw [S.eq_of_nnreal_lem_539 hγ co h]
  linarith [S.aux_le_lem_6992 (ι := ι) hγ (aux_lem_31501 (aux_lem_15755 d) h)
    ⟨_, (aux_lem_5172 _).1.aux_sym_4518 fun l hl => aux_lem_15738 (Finset.mem_range.1 hl) (h_step_38134 l hl).fix'⟩]

end aux_sym_4249.AuxNs4096.MeasureSubmoduleNs3
